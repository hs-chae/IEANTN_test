"""Require independently replayed Lean goals to reject specific source/image changes."""
import os
from pathlib import Path
import subprocess
import re
import sys
import tempfile

def check(cache, logs):
    env=os.environ.copy()
    tests={
      "opcode": ('import ASL.Decode\nopen BinaryLCM BinaryLCM.ASL\n',
        'example : (decode 0xaa0003e8).bind toInstr = some (instruction 0) := by decide',
        'example : (decode 0xaa0003e9).bind toInstr = some (instruction 0) := by decide'),
      "carry": ('import ASL.ArithmeticCorrespondence\nopen BinaryLCM.ASL.Carry\n',
        'example : (formula (0xffffffffffffffff#64) 0 true).2.getLsbD 1 = true := by decide',
        'example : (formula (0xffffffffffffffff#64) 0 false).2.getLsbD 1 = true := by decide'),
      "unsupported": ('import ASL.CoreCache\nopen BinaryLCM.ASL BinaryLCM.ASL.CoreLanguage\n',
        'example : (specialise [] (.atom ["bit","x"])).isSome = true := by decide',
        'example : (specialise [] (.atom ["UnrecognizedHelper","(",")"])).isSome = true := by decide'),
    }
    with tempfile.TemporaryDirectory(dir=cache) as tmp:
        path=Path(tmp)/"Mutation.lean"
        for k,(header,positive,negative) in tests.items():
            for phase,statement,should_pass in [('control',positive,True),('changed',negative,False)]:
                path.write_text(header+statement+"\n")
                run=subprocess.run(['lean',str(path)],cwd=cache,env=env,capture_output=True,text=True)
                log=run.stdout+run.stderr
                (logs/f'mutation-{k}-{phase}.log').write_text(log)
                if should_pass != (run.returncode==0) or (not should_pass and "Tactic `decide`" not in log):
                    raise RuntimeError(f'unexpected {k} {phase} result: {log}')
            print(f'{k}: control passed and changed proposition rejected')
        # Replay the *original proof* against a cache containing an actual
        # changed source helper. Keep the positive cache completely isolated.
        mutant = Path(tmp) / "changed-library"
        library = mutant / "ASL"
        library.mkdir(parents=True)
        for artifact in (cache / "ASL").glob("*.olean"):
            if artifact.stem != "ReaderInputs":
                (library / artifact.name).symlink_to(artifact.resolve())
        text = (cache / "ASL/ReaderInputs.lean").read_text()
        changed,n = re.subn(r"(bit c = if UInt\(result\) == unsigned_sum then )'0'( else )'1'",
                            r"\1'1'\2'0'", text)
        if n != 1:
            raise ValueError("could not identify the carry-producing ASL expression")
        (library / "ReaderInputs.lean").write_text(changed)
        mutenv = dict(env, LEAN_PATH=str(mutant) + os.pathsep + env["LEAN_PATH"])
        subprocess.run(["lean","-o","ASL/ReaderInputs.olean","ASL/ReaderInputs.lean"],
                       cwd=mutant, env=mutenv, check=True)
        source = Path(__file__).resolve().parent
        checked = subprocess.run(["lean","-s","65536","ASL/ArithmeticSource.lean"],cwd=source,
                                 env=mutenv,capture_output=True,text=True)
        details = checked.stdout + checked.stderr
        (logs/"mutation-official-carry.log").write_text(details)
        if checked.returncode == 0 or "Tactic `decide`" not in details or "addWithCarry" not in details:
            raise RuntimeError(f"expected carry source certificate rejection: {details}")
        print("actual carry-expression mutation rejected by the source certificate")

if __name__=='__main__':
    check(Path(sys.argv[1]),Path(sys.argv[2]))
