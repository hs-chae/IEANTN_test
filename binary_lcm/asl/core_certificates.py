"""Emit proof candidates for individual Execute bodies and program sites."""
from pathlib import Path
from collections import defaultdict
import json
import sys

EXTERNAL = {"umulh.xml", "madd.xml", "msub.xml", "udiv.xml", "str_reg_gen.xml", "ret.xml"}

def generate(cache: Path, out: Path):
    words = json.loads((cache / "decodes.json").read_text())
    pages = defaultdict(list)
    for i, word in enumerate(words):
        if word["file"] not in EXTERNAL:
            pages[word["file"]].append(i)
    code = [
        "import ASL.CoreLanguage", "import ASL.PlatformQuote", "import ASL.LocalValues",
        "import Mathlib.Tactic.Eval", "import Lean.Elab.Deriving.ToExpr",
        "namespace BinaryLCM.ASL.CoreLanguage", "open BinaryLCM.Reference",
        "set_option maxRecDepth 30000", "set_option maxHeartbeats 6000000",
        *[f"deriving instance Lean.ToExpr for {t}" for t in ("Expr","Test","Atom","Cmd")],
        "def fileAt : Nat → String"
    ]
    for i, word in enumerate(words):
        code.append(f'  | {i} => {json.dumps(word["file"])}')
    code += ['  | _ => ""', 'theorem files_checked : ∀ i : Fin 41, (decode (loadedWord i).toNat).map Decoded.file = some (fileAt i) := by decide',
             'def rawBody (file : String) : Option Offside.Code := do let raw ← OperationSource.raw file; Offside.compile (← Lexer.bytes raw)']
    for file, sites in pages.items():
        tag=Path(file).stem
        code += [f'def body_{tag} := asl_checked_code% (rawBody "{file}")',
                 f'theorem parse_{tag} : rawBody "{file}" = some body_{tag} := by rfl']
        for i in sites:
            code += [f'def cmd{i} : Cmd := eval% ((specialise (Local.frozenEnv {i}) body_{tag}).getD .skip)',
                     f'theorem specialise_{i} : specialise (Local.frozenEnv {i}) body_{tag} = some cmd{i} := by rfl',
                     f'theorem site_{i} (d : Decoded) (hf : d.file = "{file}") (j : Jump) (s : State) :',
                     f'    exec j d (Local.frozenEnv {i}) s = (cmd{i}.run j ⟨s,fun _ => none,false⟩).map finish :=',
                     f'  exec_via_certificate (by change rawBody d.file = _; rw [hf]; exact parse_{tag}) specialise_{i}']
    code += ['end BinaryLCM.ASL.CoreLanguage','']
    out.write_text("\n".join(code))

if __name__ == "__main__":
    generate(Path(sys.argv[1]), Path(sys.argv[2]))
