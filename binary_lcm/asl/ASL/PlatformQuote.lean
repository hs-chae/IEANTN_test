import Lean
import ASL.PlatformControl

namespace BinaryLCM.ASL.Offside
/-- A closed-code cache is an elaboration optimization. Each checked equality
    below recomputes the source parser in the kernel. -/
private def quoteCode : Code → Lean.Expr
  | .skip => Lean.mkConst ``Code.skip
  | .atom ts => Lean.mkApp (Lean.mkConst ``Code.atom) (Lean.toExpr ts)
  | .unsupported ts => Lean.mkApp (Lean.mkConst ``Code.unsupported) (Lean.toExpr ts)
  | .seq p q => Lean.mkApp2 (Lean.mkConst ``Code.seq) (quoteCode p) (quoteCode q)
  | .branch c p q => Lean.mkApp3 (Lean.mkConst ``Code.branch) (Lean.toExpr c) (quoteCode p) (quoteCode q)
  | .arm e t p q => Lean.mkApp4 (Lean.mkConst ``Code.arm) (Lean.toExpr e) (Lean.toExpr t)
      (quoteCode p) (quoteCode q)

open Lean Elab Term in
elab "asl_checked_code% " p:term : term => do
  let c ← elabTermEnsuringType p (some (mkApp (mkConst ``Option [.zero]) (mkConst ``Code)))
  let some result ← unsafe Meta.evalExpr (Option Code) (mkApp (mkConst ``Option [.zero]) (mkConst ``Code)) c |
    throwError "source is outside the offside statement grammar"
  pure (quoteCode result)

end BinaryLCM.ASL.Offside
