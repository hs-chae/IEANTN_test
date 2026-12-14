#!/usr/bin/env python3
"""Compare three terminating post-test loops on the pinned historical executable."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

asli = Path(sys.argv[1]).resolve()
here = Path(__file__).resolve().parent
pin = "5565e7c78abb72a317940aafdd18b6be845b6640"
sha = lambda data: hashlib.sha256(data).hexdigest()
if subprocess.check_output(["git","-C",str(asli),"rev-parse","HEAD"],text=True).strip() != pin:
    raise ValueError("wrong historical revision")
for path in ("asl.ott","tcheck.ml","eval.ml","asli.ml","prelude.asl"):
    if (asli/path).read_bytes() != subprocess.check_output(["git","-C",str(asli),"show",f"{pin}:{path}"]):
        raise ValueError(path)
program = here/"control.asl"
queries = ["RepeatCount(1)","RepeatCount(2)","TableLevelWitness()"]
run = subprocess.run([str(asli/"asli"),str(program)],cwd=asli,input="\n".join(queries+[":quit",""]),
                     text=True,capture_output=True,check=True)
answers = [int(x) for x in re.findall(r"^([0-9]+)$",run.stdout,re.M)]
if answers != [2,1,13] or run.stderr:
    raise ValueError((run.stdout,run.stderr))
print(json.dumps({"revision":pin,"executable_sha256":sha((asli/"asli").read_bytes()),
                  "control_sha256":sha(program.read_bytes()),"queries":queries,"results":answers,
                  "witness":"13 encodes one descriptor read and outgoing level three",
                  "scope":"post-test loop control probes; no complete historical MMU invocation"},indent=2))
