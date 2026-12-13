import ASLLang.Control
import ASL.Producer

namespace BinaryLCM.LanguageReference
open BinaryLCM.ASL

theorem control_equal : @ACL.run = @Offside.Code.run := by
  funext σ ρ service state code
  exact ACL.run_eq service state code

def satisfies (svc : Offside.Service σ ρ) (p : Offside.Code) (s : σ) (v : Offside.Exit σ ρ) :=
  ACL.run svc s p = some v

theorem satisfies_equal : @satisfies = @Offside.Evaluates := by
  funext σ ρ service code s v
  apply propext
  exact (ACL.run_eq service s code ▸ Offside.run_iff : satisfies service code s v ↔ _)

/-- Evaluate the parsed condition. The comparison model is absent from the
definition, even from its existence proof. The failure default is unreachable. -/
def condition (i : Control.Inputs) : Bool :=
  ((Control.parse Source.conditionText).bind (fun p => Control.execute p i)).getD false

theorem condition_returns (i : Control.Inputs) :
    ((Control.parse Source.conditionText).bind (fun p => Control.execute p i)) =
      some (CoreLanguage.condCall i) := by
  have h : Control.SourceRuns i (CoreLanguage.condCall i) := Classical.choose_spec _
  obtain ⟨p,hp,hr⟩ := h
  simpa [hp] using (Control.execute_iff p i _).mpr hr

theorem condition_equal : condition = CoreLanguage.condCall := by
  funext i
  simp [condition,condition_returns]

end BinaryLCM.LanguageReference
