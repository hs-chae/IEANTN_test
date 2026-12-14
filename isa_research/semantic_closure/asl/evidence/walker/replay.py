#!/usr/bin/env python3
"""Run the complete archived walker on the original ASLi and a controlled PE."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET


def sha(data):
    return hashlib.sha256(data).hexdigest()


def record(line):
    tokens = iter(re.findall(r"[{},=]|\.[A-Za-z_0-9]+|[0-9]+'[01]+'|[A-Za-z_0-9]+", line))

    def value(token):
        if token == "{":
            result = {}
            field = next(tokens)
            while field != "}":
                if not field.startswith(".") or next(tokens) != "=":
                    raise ValueError(field)
                result[field[1:]] = value(next(tokens))
                sep = next(tokens)
                if sep == "}":
                    return result
                if sep != ",":
                    raise ValueError(sep)
                field = next(tokens)
            return result
        bits = re.fullmatch(r"([0-9]+)'([01]+)'", token)
        if bits:
            if int(bits[1]) != len(bits[2]):
                raise ValueError(token)
            return int(bits[2], 2)
        if token.isdecimal():
            return int(token)
        return {"TRUE": True, "FALSE": False}.get(token, token)

    result = value(next(tokens))
    if next(tokens, None) is not None:
        raise ValueError("trailing record fields")
    return result


here = Path(__file__).resolve().parent
source, interpreter = (Path(arg).resolve() for arg in sys.argv[1:])
pin = "5565e7c78abb72a317940aafdd18b6be845b6640"
original = source.read_bytes()
if sha(original) != "a6e491c9c4f1f8ef654fab54dabaa2e303ba2851e4681015588111d6c525c88a":
    raise ValueError("wrong Arm source")
if subprocess.check_output(["git", "-C", interpreter, "rev-parse", "HEAD"], text=True).strip() != pin:
    raise ValueError("wrong interpreter")
for name in ("eval.ml", "value.ml", "prelude.asl", "asl.ott", "tcheck.ml", "asli.ml"):
    if (interpreter / name).read_bytes() != subprocess.check_output(["git", "-C", interpreter, "show", f"{pin}:{name}"]):
        raise ValueError(name)
root = ET.fromstring(original)


def body(name):
    element, = (p for p in root.iter("ps") if p.get("name", "").endswith("/" + name))
    return "".join(element.find("pstext").itertext())


types = ["AccType", "Fault", "FullAddress", "FaultRecord", "MemType", "DeviceType", "MemAttrHints", "MemoryAttributes",
         "AddressDescriptor", "Permissions", "DescriptorUpdate", "TLBRecord", "AccessDescriptor"]
faults = ["AArch64.CreateFaultRecord", "AArch64.AccessFlagFault", "AArch64.TranslationFault",
          "AArch64.AddressSizeFault", "AArch64.NoFault"]
header = "\n".join(body(name) for name in types + faults) + "\n" + (here / "environment.asl").read_text()
version_helpers = ["AArch64.HaveHPDExt", "Have52BitPAExt", "Have52BitVAExt", "HaveBlockBBM",
                   "HaveCommonNotPrivateTransExt", "HaveE0PDExt", "HaveExtendedExecuteNeverExt",
                   "HaveNVExt", "HaveNV2Ext", "HaveSmallPageTblExt", "HaveMTEExt", "HaveMPAMExt",
                   "HaveEMPAMExt", "HaveUAOExt", "HavePANExt", "HaveTrapLoadStoreMultipleDeviceExt"]
header += "\n" + body("ArchVersion") + "\nboolean HasArchVersion(ArchVersion v)\n    return v == ARMv8p0;\n"
profile_helpers = ["HaveSecureEL2Ext", "HaveVirtHostExt", "HavePACExt", "HighestEL", "HighestELUsingAArch32",
                   "HaveAArch32EL", "SCR_GEN", "IsSecureBelowEL3", "UsingAArch32", "IsSecure",
                   "ELStateUsingAArch32K", "ELStateUsingAArch32", "ELUsingAArch32", "IsSecureEL2Enabled", "EL2Enabled",
                   "ELIsInHost", "IsInHost", "HasS2Translation", "S1TranslationRegime", "AddrTop", "PAMax", "IsFault"]
helper_slices = {}
for name in version_helpers + profile_helpers:
    text, changes = re.subn(r"(?<=[A-Za-z0-9_])<([A-Za-z0-9_:+ -]+)>", r"[\1]", body(name))
    helper_slices[name] = changes
    header += "\n" + text + "\n"
cache_and_ptw = ["AArch64.AccessUsesEL", "MAIR", "SCTLR", "Cacheability", "Allocation", "DefaultPARTID", "DefaultPMG", "DefaultMPAMinfo",
                 "GenMPAMcurEL", "CreateAccessDescriptorPTW", "MemAttrDefaults", "S1CacheDisabled",
                 "ShortConvertAttrsHints", "LongConvertAttrsHints", "WalkAttrDecode", "AArch64.S1AttrDecode"]
for name in cache_and_ptw:
    text, changes = re.subn(r"(?<=[A-Za-z0-9_])<([A-Za-z0-9_:+ -]+)>", r"[\1]", body(name))
    helper_slices[name] = changes
    header += "\n" + text + "\n"
stage_functions = ["AArch64.AccessIsPrivileged", "AArch64.PermissionFault", "AArch64.AlignmentFault",
                   "AArch64.CheckPermission", "AArch64.CheckAndUpdateDescriptor", "AArch64.FirstStageTranslate"]
stage_body = ""
for name in stage_functions:
    text, changes = re.subn(r"(?<=[A-Za-z0-9_])<([A-Za-z0-9_:+ -]+)>", r"[\1]", body(name))
    helper_slices[name] = changes
    stage_body += "\n" + text.replace("HCR_EL2.<NV, NV1>", "HCR_EL2.[NV, NV1]") + "\n"
entry = (here / "entry.asl").read_text()
raw = body("AArch64.TranslationTableWalk")
slices, count = re.subn(r"(?<=[A-Za-z0-9_])<([A-Za-z0-9_: -]+)>", r"[\1]", raw)
if count != 71 or slices.count("HCR_EL2.<NV,NV1>") != 1:
    raise ValueError("slice conversion differs")
slices = slices.replace("HCR_EL2.<NV,NV1>", "HCR_EL2.[NV,NV1]")
decl = "    bits(64) baseregister;"
if slices.count(decl) != 1 or slices.count("    until blocktranslate;") != 1:
    raise ValueError("walker boundaries")
typed = slices.replace(decl, "    bits(52) baseaddress;\n    bits(52) outputaddress;\n" + decl)
cases = [(0x400005, "AccType_IFETCH", False, 4, 0x6001000, 7, 0),
         (0x420008, "AccType_NORMAL", False, 8, 0x6001100, 3, 1),
         (0x421000, "AccType_NORMAL", True, 8, 0x6001108, 3, 1)]
queries = []
for va, access, wr, size, *_ in cases:
    queries.extend([f"WalkAt('{va:064b}', {access}, {str(wr).upper()}, {size})", "TableReads", "LastDescriptor"])


def run(walker, commands, path):
    path.write_text(header + "\n" + walker + stage_body + entry)
    return subprocess.run([interpreter / "asli", path], cwd=interpreter,
                          input="\n".join([':set impdef "Maximum Physical Address Size" = 48', ':set impdef "Secure-only implementation" = FALSE'] + commands + [":quit", ""]), text=True, capture_output=True)


def profile_boundary(directory):
    path = directory / "implementation.asl"
    inputs = ["ArchVersion", "HasArchVersion", "HaveEL", "HaveAnyAArch32", "PAMax"]
    path.write_text("constant bits(2) EL0 = '00';\nconstant bits(2) EL1 = '01';\n" +
                    "\n".join(body(name) for name in inputs) + "\n")
    commands = ["HasArchVersion(ARMv8p0)", "HasArchVersion(ARMv8p1)", "HaveEL('00')", "HaveEL('01')",
                "HaveEL('10')", "HaveEL('11')", "HaveAnyAArch32()", "PAMax()",
                ':set impdef "Maximum Physical Address Size" = 48', "PAMax()"]
    trial = subprocess.run([interpreter / "asli", path], cwd=interpreter,
                           input="\n".join(commands + [":quit", ""]), text=True, capture_output=True)
    lines = trial.stdout.split("Type :? for help\n")[-1].splitlines()
    tag = "Evaluation error: "
    values = [line.split(tag, 1)[-1] if tag in line else line for line in lines]
    unnamed = "unnamed IMPLEMENTATION_DEFINED behavior"
    if trial.returncode or trial.stderr or values != ["TRUE", unnamed, "TRUE", "TRUE", unnamed, unnamed, unnamed,
                                                      'Unknown value for IMPLEMENTATION_DEFINED "Maximum Physical Address Size"', "48"]:
        raise ValueError((trial.stdout, trial.stderr))
    return {"original_declarations": inputs, "commands": commands, "results": values}


observed = []
stage_observations = []
workload_receipts = []
workload = [(0x400000 + 4*i, "AccType_IFETCH", False, 4, 0x6001000, 7, 0) for i in range(41)]
for i in range(512):
    va = 0x420008 + 8*i
    workload.append((va, "AccType_NORMAL", True, 8, 0x6001100 if va < 0x421000 else 0x6001108, 3, 1))
with tempfile.TemporaryDirectory() as tmp:
    boundary = profile_boundary(Path(tmp))
    path = Path(tmp) / "walker.asl"
    failure = run(raw, [], path)
    raw_line = next(i for i, line in enumerate(path.read_text().splitlines(), 1) if "IsZero(inputaddr<top:inputsize>)" in line)
    if failure.returncode != 1 or f'line {raw_line} char ' not in failure.stdout or "Parser error" not in failure.stdout:
        raise ValueError(failure.stdout)
    inference = run(slices, [], path)
    width_line = next(i for i, line in enumerate(path.read_text().splitlines(), 1)
                      if "baseaddress = ZeroExtend(baseregister[47:baselowerbound]" in line)
    if inference.returncode != 1 or f"line {width_line} char " not in inference.stdout or "Unable to infer value of type parameter" not in inference.stdout:
        raise ValueError(inference.stdout)
    for native_guard in (True, False):
        walker = typed if native_guard else typed.replace("    until blocktranslate;", "    until !blocktranslate;")
        completed = run(walker, queries, path)
        lines = completed.stdout.split("Type :? for help\n")[-1].splitlines()
        if completed.returncode or completed.stderr or len(lines) != 3 * len(cases):
            raise ValueError((completed.stdout, completed.stderr))
        for i, (va, access, wr, size, leaf, ap, xn) in enumerate(cases):
            result = record(lines[3*i])
            reads, last = map(int, lines[3*i+1:3*i+3])
            addr, flags = result["addrdesc"], result["descupdate"]
            fault = addr["fault"]
            expected_fault = "Fault_AccessFlag" if native_guard else "Fault_None"
            if (reads, last, fault["statuscode"], flags["AF"], flags["AP"], result["CnP"]) != (
                    1 if native_guard else 2, 0x6000010 if native_guard else leaf, expected_fault,
                    "UNINITIALIZED", "UNINITIALIZED", 0):
                raise ValueError(result)
            if native_guard:
                if (fault["level"], fault["acctype"], fault["write"], fault["secondstage"], fault["s2fs1walk"]) != (3, access, wr, False, False):
                    raise ValueError(fault)
            else:
                if (addr["paddress"], result["level"], result["blocksize"], result["perms"], result["GP"],
                    result["contiguous"], flags["descaddr"]["paddress"]["address"]) != (
                    {"address": va, "NS": 1}, 3, 4096, {"ap": ap, "xn": xn, "xxn": 0, "pxn": 0}, 0, False, leaf):
                    raise ValueError(result)
                hint = {"attrs": 3, "hints": 3, "transient": False}
                attrs = addr["memattrs"]
                if (attrs["memtype"], attrs["shareable"], attrs["outershareable"], attrs["tagged"], attrs["inner"], attrs["outer"]) != (
                        "MemType_Normal", False, False, False, hint, hint):
                    raise ValueError(attrs)
            observed.append({"guard": "original" if native_guard else "explicitly negated", "input": hex(va),
                             "access": access, "write": wr, "size": size, "table_reads": reads,
                             "last_descriptor": hex(last), "fault": fault, "address": hex(addr["paddress"]["address"]),
                             "permissions": result["perms"], "memory_attributes": addr["memattrs"], "level": result["level"], "block_size": result["blocksize"],
                             "CnP": result["CnP"], "AF": flags["AF"], "AP": flags["AP"], "record_sha256": sha(lines[3*i].encode())})
    for native_guard in (True, False):
        for initialize in (False, True):
            walker = typed if native_guard else typed.replace("    until blocktranslate;", "    until !blocktranslate;")
            if initialize:
                if walker.count("    TLBRecord result;") != 1:
                    raise ValueError("result initializer")
                walker = walker.replace("    TLBRecord result;", "    TLBRecord result;\n    result.descupdate.AF = FALSE;\n    result.descupdate.AP = FALSE;")
            calls = list(cases)
            if initialize and not native_guard:
                calls.extend([(0x400000, "AccType_NORMAL", True, 8, 0x6001000, 7, 0),
                              (0x420008, "AccType_IFETCH", False, 4, 0x6001100, 3, 1)])
            control_count = len(calls)
            calls.extend(workload)
            transcript = hashlib.sha256()
            counts = {}
            commands = []
            for va, access, wr, size, *_ in calls:
                commands.extend([f"StageAt('{va:064b}', {access}, {str(wr).upper()}, {size})", "TableReads", "LastDescriptor"])
            completed = run(walker, commands, path)
            af_guard, = (n for n, row in enumerate(path.read_text().splitlines(), 1) if row.strip() == "if result.AF then")
            lines = completed.stdout.split("Type :? for help\n")[-1].splitlines()
            if completed.returncode or completed.stderr or len(lines) != 3 * len(calls):
                raise ValueError((completed.stdout, completed.stderr))
            for i, (va, access, wr, size, leaf, *_) in enumerate(calls):
                reads, last = map(int, lines[3*i+1:3*i+3])
                if reads != (1 if native_guard else 2) or last != (0x6000010 if native_guard else leaf):
                    raise ValueError((reads,last))
                outcome = lines[3*i]
                if not initialize:
                    if f"line {af_guard} char " not in outcome or "Evaluation error: boolean expected" not in outcome:
                        raise ValueError(outcome)
                    status = "boolean expected at CheckAndUpdateDescriptor result.AF"
                else:
                    addr = record(outcome)
                    status = addr["fault"]["statuscode"]
                    denied = (access == "AccType_IFETCH" and va // 4096 != 0x400) or (wr and va // 4096 == 0x400)
                    expected = "Fault_AccessFlag" if native_guard else "Fault_Permission" if denied else "Fault_None"
                    if status != expected or (status == "Fault_None" and addr["paddress"] != {"NS":1, "address":va}):
                        raise ValueError(addr)
                    if native_guard and (addr["fault"]["level"], addr["fault"]["acctype"], addr["fault"]["write"]) != (3, access, wr):
                        raise ValueError(addr)
                observation = {"guard": "original" if native_guard else "explicitly negated",
                    "initializer": "two explicit FALSE fields" if initialize else "original", "input": hex(va),
                    "access": access, "write": wr, "size": size, "table_reads": reads, "last_descriptor": hex(last),
                    "outcome": status}
                if i < control_count:
                    stage_observations.append(observation)
                else:
                    counts[status] = counts.get(status, 0) + 1
                    observation["source_result"] = addr if initialize else "error at original AF guard"
                    transcript.update((json.dumps(observation, sort_keys=True) + "\n").encode())
            workload_receipts.append({"guard": "original" if native_guard else "explicitly negated",
                  "initializer": "two explicit FALSE fields" if initialize else "original",
                  "fetch_sites": 41, "eight_byte_output_slots": 512, "outcomes": counts,
                  "ordered_transcript_sha256": transcript.hexdigest()})
print(json.dumps({"release_sha256": sha(original), "asli_revision": pin, "binary_sha256": sha((interpreter / "asli").read_bytes()),
                  "walker_sha256": sha(raw.encode()), "native_body_sha256": sha(typed.encode()),
                  "width_locals": ["bits(52) baseaddress", "bits(52) outputaddress"], "slice_delimiters": count,
                  "group_field_delimiters": 1, "raw_parser_failure": "first IsZero(inputaddr<top:inputsize>)",
                  "unannotated_type_failure": "ZeroExtend for baseaddress", "original_types": types, "original_fault_functions": faults,
                  "complete_cache_and_access_declarations": cache_and_ptw, "helper_slice_conversions": helper_slices,
                  "supplied_environment": "Register banks, Armv8.0 version, EL0/EL1 present, AArch64 only, physical memory and residual interfaces. The named controls are maximum PA size 48 and secure-only FALSE.",
                  "profile_implementation_boundary": boundary,
                  "results": observed, "original_stage_functions": stage_functions, "stage_results": stage_observations, "workload_stage_results": workload_receipts, "original_feature_helpers": version_helpers + profile_helpers}, indent=2))
