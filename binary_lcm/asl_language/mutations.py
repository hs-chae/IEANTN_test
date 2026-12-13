#!/usr/bin/env python3
"""Run positive, discriminating, and fail-closed controls on the compiled proof."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile

CONTROLS = {
    "positive-and-semantic": (
        """
import ASLLang.Audit
import ASLLang.MutationWitnesses
open BinaryLCM.LanguageReference
#check MutationWitnesses.changed_branch
#check MutationWitnesses.deleted_sequence
#check MutationWitnesses.changed_flags
#check Orr.no_hoist
run_cmd Lean.Elab.Command.liftTermElabM do
  Audit.checkProvider `BinaryLCM.LanguageReference.quantitative_positive
""",
        None,
    ),
    "delete-language-provider": (
        """
import ASLLang.Audit
run_cmd Lean.Elab.Command.liftTermElabM do
  let old ← Lean.getConstInfo `BinaryLCM.Reference.quantitative_positive
  let current ← Lean.getConstInfo `BinaryLCM.LanguageReference.quantitative_positive
  unless ← Lean.Meta.isDefEq old.type current.type do
    throwError "old and new endpoints differ in type"
  BinaryLCM.LanguageReference.Audit.checkProvider old.name
""",
        "missing proof-value path from BinaryLCM.Reference.quantitative_positive to BinaryLCM.LanguageReference.execution_and_quantitative",
    ),
    "erase-required-rule": (
        """
import ASLLang.MutationWitnesses
open BinaryLCM.LanguageReference
example : ACL.compile {seqClause := []} = some ACL.standard := by
  rw [MutationWitnesses.deleted_sequence]
  rfl
""",
        "none = some ACL.standard",
    ),
}


def main(out):
    root = out / "mutations"
    root.mkdir(exist_ok=False)
    receipt = {}
    with tempfile.TemporaryDirectory(prefix="primecover-rule-controls-") as temp:
        for name, (code, error) in CONTROLS.items():
            src = Path(temp) / "Probe.lean"
            src.write_text(code)
            proc = subprocess.run(
                ["lean", "-s", "65536", src],
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            (root / (name + ".log")).write_text(proc.stdout)
            if error is None:
                passed = proc.returncode == 0
            else:
                passed = proc.returncode != 0 and error in " ".join(proc.stdout.split())
            if not passed:
                raise RuntimeError(
                    f"{name}: unexpected outcome; inspect {root / (name + '.log')}"
                )
            receipt[name] = {"exit": proc.returncode, "expected_diagnostic": error}
    (root / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
