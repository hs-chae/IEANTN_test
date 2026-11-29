#!/usr/bin/env python3
"""Execute six NONEXPERIMENTAL mathematical source audits with actual no-auth preflights.

Mathematical assessment is independent of the mechanical submission gate.
The existing controller and isolated executor are reused without permission changes.
"""
import argparse
import base64
import concurrent.futures
from collections import deque
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
import time

HERE = Path(__file__).resolve().parent
DATA = Path("/data/ivy-rh-frontier-20261128/pnt/source-audit")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def load(path):
    def unique(items):
        result = {}
        for key, value in items:
            need(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(Path(path).read_bytes(), object_pairs_hook=unique,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))


def pin(path):
    return {"path": str(path), "sha256": sha(path)}


def save(path, data):
    path = Path(path)
    need(not path.exists(), "Fresh receipt required: " + str(path))
    temporary = path.with_suffix(path.suffix + ".tmp")
    need(not temporary.exists(), "Stale receipt temporary")
    temporary.write_text(json.dumps(data, indent=2) + "\n")
    os.link(temporary, path)
    temporary.unlink()


def available_ram():
    return 1024 * int(next(l.split()[1] for l in Path("/proc/meminfo").read_text().splitlines()
                           if l.startswith("MemAvailable:")))


def launch(lock, fixture, slot, label):
    directory = lock.parent
    need(available_ram() >= (256 + 64)*2**30, "Preserved host RAM admission reserve unavailable")
    unit = "ivy-rhfrontier-audit-" + label.replace("_", "-").lower()
    command = ["systemd-run", "--user", "--unit=" + unit, "--collect", "--wait", "--pipe",
               "-p", "MemoryMax=64G", "-p", "MemorySwapMax=0", "-p", "CPUQuota=400%"]
    if os.environ.get("CODEX_HOME"):
        # Forward the unchanged active account location, never expose it to the worker.
        command += ["--setenv=CODEX_HOME=" + os.environ["CODEX_HOME"]]
    command += ["--setenv=PATH=" + os.environ["PATH"]]
    cores = list(range(64 + slot*4, 68 + slot*4))
    need(set(cores) <= os.sched_getaffinity(0), "Assigned CPU cores unavailable")
    command += ["/usr/bin/taskset", "-c", ",".join(map(str, cores)),
                "/usr/bin/time", "-v", "-o", str(directory / (label + ".time")),
                sys.executable, *(["-"+"O"*sys.flags.optimize] if sys.flags.optimize else []), str(HERE / "native_trial.py"), "--lock", str(lock)]
    if fixture:
        command.append("--fixture")
    record = {"command": command, "unit": unit, "cpus": cores,
              "available_RAM_at_admission_bytes": available_ram(), "start_unix": time.time(),
              "controller_sha256": sha(HERE / "native_trial.py"),
              "lock_sha256": sha(lock), "fixture": fixture}
    save(directory / (label + ".LAUNCH.json"), record)
    started = time.monotonic()
    with (directory / (label + ".stdout")).open("wb") as stdout, (directory / (label + ".stderr")).open("wb") as stderr:
        p = subprocess.run(command, stdout=stdout, stderr=stderr)
    record.update(returncode=p.returncode, wall_seconds=time.monotonic()-started,
                  stdout_sha256=sha(directory / (label + ".stdout")),
                  stderr_sha256=sha(directory / (label + ".stderr")))
    save(directory / (label + ".EXECUTION.json"), record)
    need(p.returncode == 0, "Trial/fixture process failed; preserved exact output for " + label)
    return record


def accept_fixture(directory, lock_path):
    lock = load(lock_path)
    out = Path(lock["out"])
    result = load(out / "result.json")
    need(result.get("mode") == "NOAUTH_FINAL_CONFIG_FIXTURE", "Not an actual no-auth fixture")
    need(result.get("credentials_mounted_in_worker") is False, "Worker credential boundary failed")
    need(result.get("private_reasoning_collected") is False, "Private reasoning collection enabled")
    need(result.get("mechanical_submission_gate_passed") is True, "Fixture failed export gate")
    need(result.get("stop_reason") is None and result.get("infrastructure_error") is None, "Incomplete fixture")
    need(result.get("artifact_export", {}).get("consistent") is True, "Fixture artifact changed")
    bodies = []
    for item in load(out / "executor/transport.json"):
        if item.get("direction") != "from_executor":
            continue
        message = item.get("message", {})
        params = message.get("params", {})
        if message.get("method") == "process/output" and params.get("stream") == "stdout":
            bodies.append(base64.b64decode(params["chunk"], validate=True))
    probes = []
    for line in b"".join(bodies).splitlines():
        try:
            value = json.loads(line)
        except (ValueError, UnicodeDecodeError):
            continue
        if isinstance(value, dict) and "host_absent" in value:
            probes.append(value)
    need(len(probes) == 1, "Actual worker probe missing or ambiguous")
    probe = probes[0]
    for key in ("host_absent", "controller_canary_absent", "auth_absent", "genericLean_available", "assigned_source_identity_ok", "primary_catalog_ok", "supplement_identity_ok", "annotations_identity_ok"):
        need(probe.get(key) is True, "Actual runtime probe failed: " + key)
    need(probe["pid_namespace"] != os.readlink("/proc/self/ns/pid"), "Worker PID namespace not isolated")
    need(probe["net_namespace"] != os.readlink("/proc/self/ns/net"), "Worker network namespace not isolated")
    receipt = {"status": "PASS_EXACT_SOURCE_AUDIT_RUNTIME_AND_NATIVE_ISOLATION",
               "fixture_lock_path": str(lock_path),
               "runtime_sha256": lock["runtime"]["sha256"],
               "packet_manifest_sha256": lock["packet_manifest"]["sha256"],
               "controller_sha256": sha(HERE / "native_trial.py"),
               "backend_result_sha256": sha(out / "result.json"),
               "raw_transport_sha256": sha(out / "executor/transport.json"),
               "actual_worker_probe": probe, "external_model_inference_calls": 0,
               "scope": "Assigned OS/runtime/tool fixture, not mathematical acceptance"}
    path = directory / ("PREFLIGHT_o" + str(lock["python_optimization"]) + ".json")
    if path.exists():
        need(load(path) == receipt, "Existing preflight no longer matches its actual evidence")
    else:
        save(path, receipt)
    return path


def one(trial, slot, fixture_only, root_review):
    directory = Path(trial['directory'])
    optimization = sys.flags.optimize
    fixture_lock = directory / ('FIXTURE_LOCK_o' + str(optimization) + '.json')
    if fixture_only:
        revised = load(trial['fixture_lock'])
        revised['out'] = str(directory / ('fixture-o' + str(optimization)))
        revised['python_optimization'] = optimization
        save(fixture_lock, revised)
        launch(fixture_lock, True, slot, trial['trial'] + '-fixture-o' + str(optimization))
        preflight = accept_fixture(directory, fixture_lock)
        return {'trial':trial['trial'], 'status':'PASS_EXACT_SOURCE_AUDIT_NOAUTH_FIXTURE',
                'python_optimization':optimization,'preflight':pin(preflight)}
    need(root_review is not None, 'Actual parent review path required before inference')
    preflights = [directory / ('PREFLIGHT_o'+str(i)+'.json')for i in range(3)]
    for preflight in preflights:
        need(load(preflight)['status']=='PASS_EXACT_SOURCE_AUDIT_RUNTIME_AND_NATIVE_ISOLATION',
             'Every assigned actual CLI route must pass normal/O/OO before inference')
    lock = load(directory/'FIXTURE_LOCK_o0.json')
    protocol = load(HERE/'PROTOCOL.json')
    lock.update(fixture=False,out=str(directory/'audit-proposal-v1'),preflight=pin(preflights[0]),
                model=protocol['model']['alias'],effort=protocol['model']['reasoning_effort'],
                resources=protocol['budgets'],corpus_freeze=pin(HERE/'CORPUS_MANIFEST.json'),
                root_review=pin(root_review))
    path=directory/'AUDIT_LOCK_v1.json';save(path,lock)
    launch(path,False,slot,trial['trial']+'-proposal-v1')
    result_path=directory/'audit-proposal-v1/result.json';result=load(result_path)
    summary={'trial':trial['trial'],'classification':'NONEXPERIMENTAL_AUDIT_PROPOSAL_ONLY',
             'status':'EXECUTED_REQUIRES_INDEPENDENT_SOURCE_AND_CLAIM_ACCEPTANCE',
             'result_sha256':sha(result_path),
             'mechanical_submission_gate_passed':result.get('mechanical_submission_gate_passed'),
             'stop_reason':result.get('stop_reason'),'artifact_export':result.get('artifact_export'),
             'no_mathematical_or_source_audit_acceptance_inferred':True}
    save(directory/'AUDIT_EXECUTION_SUMMARY_v1.json',summary)
    return summary


def main():
    parser=argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--fixture-only',action='store_true')
    parser.add_argument('--jobs',type=int,default=3)
    parser.add_argument('--root-review',type=Path)
    a=parser.parse_args()
    need(1<=a.jobs<=3,'Parent-approved maximum three concurrent nonexperimental audit workers')
    rows=load(HERE/'PREPARED_AUDITS_v3.json')['trials']
    need(len(rows)==6,'Exact six audit groups required')
    pending=deque(rows);gate=threading.Lock()
    def wave(slot):
        results=[]
        while True:
            with gate:
                if not pending:break
                row=pending.popleft()
            results.append(one(row,slot,a.fixture_only,a.root_review))
        return results
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs)as pool:
        result=[entry for group in pool.map(wave,range(a.jobs))for entry in group]
    suffix='FIXTURE_o'+str(sys.flags.optimize)if a.fixture_only else'AUDIT_PROPOSALS'
    save(DATA/(suffix+'_SUMMARY_v3.json'),{'status':'COMPLETE_EXECUTION_NOT_SOURCE_OR_MATH_ACCEPTANCE',
          'classification':'NONEXPERIMENTAL_SOURCE_AUDIT','rows':result})
    print(json.dumps({'status':'COMPLETE_NONEXPERIMENTAL_EXECUTION','groups':len(result),
                      'fixture':a.fixture_only,'optimization':sys.flags.optimize}))

if __name__=='__main__':main()
