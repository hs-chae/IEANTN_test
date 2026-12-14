"""Probe the original interpreter's normal, early, exceptional and ill-typed branches."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

interp=Path(sys.argv[1]).resolve()
control=Path(__file__).with_name("control.asl").resolve()
cmds=["Visits = 0;","Scalar(TRUE)","Visits","Visits = 0;","Scalar(FALSE)","Visits","Visits = 0;","TupleReturn()","Visits",
      "ReturnVoid();","Visits","Visits = 0;","LoopReturn()","Visits","Visits = 0;","TryReturn()","Visits","Visits = 0;",
      "NestedFailure()","Visits","NoReturn()","Visits"]
def call(file,commands):
    return subprocess.run([interp/"asli",file],input="\n".join(commands+[":quit",""]),cwd=interp,text=True,capture_output=True)
run=call(control,cmds)
values=[l.split("Evaluation error: ")[-1] for l in run.stdout.split("Type :? for help\n")[-1].splitlines()]
expected=["1","1","2","2","(1, 2, 3)","123","123","4","4","6","6","assertion failure","1","no return statement","2"]
if run.returncode or run.stderr or values!=expected: raise ValueError((run.stdout,run.stderr))
invalid=[("Bad()\n    return 1;",'InternalError("Stmt_FunReturn")'),
         ("integer Bad()\n    return;",'InternalError("return type should be None")'),
         ("integer Bad()\n    return TRUE;","Type error: type integer does not match boolean")]
with tempfile.TemporaryDirectory() as d:
    file=Path(d)/"rejected.asl"
    for s,err in invalid:
        file.write_text(s+"\n");out=call(file,[])
        if not out.returncode or err not in (out.stdout+out.stderr): raise ValueError((s,out))
    file.write_text("() UnitBare()\n    return;\n")
    unit = call(file,["UnitBare()"])
    if unit.returncode or unit.stderr or "Error Value.Return(0)" not in unit.stdout: raise ValueError(unit)
    file.write_text("() BadEmptyTuple()\n    return ();\n")
    empty = call(file,[])
    if not empty.returncode or "Parser error" not in (empty.stdout+empty.stderr): raise ValueError(empty)
print(json.dumps({"unit_function_bare":"accepted; call escapes with Value.Return(0)","empty_tuple_literal":"parser-error","commands":cmds,"observations":values,"rejected":[{"source":s,"outcome":e} for s,e in invalid]},indent=2))
