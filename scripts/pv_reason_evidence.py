#!/usr/bin/env python3
"""List the `lean-noncompliant` conclusions that `check` fails for a missing `reason`, with the evidence available.

`reason` must say which obstruction a `lean-noncompliant` conclusion has: `native_decide`, or `workflow-cannot-run`
(standard axioms only). Its evidence is a build record (`scripts/ieantn.py build-record`). The research line merged
into this branch predates the field, so most of its conclusions have neither a `reason` nor a build record.

This script does not set any `reason`. For each such conclusion it reports:
  - whether the solution directory is a Lake project (`build-record` can only build those);
  - every `#print axioms` output for the conclusion's challenge theorem found in tracked files, with path and line.
    These are the authors' own records. They are not tied to source hashes, so they say what an earlier build
    printed, not what the current tree compiles to.
Usage: python3 scripts/pv_reason_evidence.py [--json docs/pv/REASON_EVIDENCE.json]
"""
import argparse, collections, json, re, subprocess, sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", help="write the full listing here")
    args = ap.parse_args()
    need = []
    for f in sorted((ROOT / "IEANTN" / "Nodes").glob("*/v*/formalization.yaml")):
        d = yaml.safe_load(f.read_text())
        for c in d.get("conclusions", []):
            for j in c.get("justifications") or []:
                if j.get("kind") == "lean-noncompliant" and j.get("reason") not in ("native_decide", "workflow-cannot-run"):
                    need.append(dict(node=d["node"]["id"], conclusion=c["id"], challenge=c.get("challenge"),
                                     justification=j.get("id"), metadata=str(f.relative_to(ROOT))))
    grep = subprocess.run(["git", "grep", "-n", "-I", "-E", r"depends on axioms: \[|does not depend on any axioms"],
                          cwd=ROOT, capture_output=True, text=True).stdout
    found = collections.defaultdict(list)
    for line in grep.splitlines():
        path, lineno, text = line.split(":", 2)
        for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
            found[m.group(1)].append((path, int(lineno), sorted(a.strip() for a in m.group(2).split(",") if a.strip())))
        for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
            found[m.group(1)].append((path, int(lineno), []))
    summary = collections.Counter()
    for n in need:
        sol = ROOT / "Solutions" / n["node"]
        n["lake_project"] = (sol / "lakefile.toml").exists() or (sol / "lakefile.lean").exists()
        recs = found.get(n["challenge"] or "", [])
        n["recorded_axioms"] = [dict(path=p, line=l, axioms=a) for p, l, a in recs]
        kinds = {("native" if any("ofReduceBool" in x for x in a) else
                  "standard" if set(a) <= STANDARD else "other") for _, _, a in recs}
        n["evidence"] = ("none" if not recs else
                         "authors' record: standard axioms only" if kinds == {"standard"} else
                         "authors' record: " + ", ".join(sorted(kinds)))
        summary[n["evidence"]] += 1
    print(f"{len(need)} lean-noncompliant conclusions without a reason, in "
          f"{len({n['node'] for n in need})} node versions; {sum(not n['lake_project'] for n in need)} of them are in "
          "solution directories that are not Lake projects")
    for k, v in summary.most_common():
        print(f"  {v:4d}  {k}")
    print("Close one with: python3 scripts/ieantn.py build-record <Node>.<version> --conclusion <conclusion>")
    if args.json:
        Path(args.json).write_text(json.dumps(dict(generated_by="scripts/pv_reason_evidence.py",
                                                    summary=dict(summary), conclusions=need), indent=1) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
