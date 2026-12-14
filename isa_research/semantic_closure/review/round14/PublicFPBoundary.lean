import OriginalClosure.FPControlAgreement
import Admission

namespace RoundFourteen
open FreshFP SemanticFP OriginalClosure.FPControl

/-- On the published raw dispatcher the same fetched comparison advances on
    a quiet NaN while the finite reference has no successor. -/
theorem raw_nan_counterexample (choice : Bool) :
    ¬Nu.nuValid RoundThirteen.nanCaller ∧
    Strict.tick strictNu strictCode RoundThirteen.nanCaller=none ∧
    Raw.step choice RoundThirteen.nanCaller=
      some {RoundThirteen.nanCaller with pc:=0x40006c,flags:=3,fpsr:=1} := by
  refine ⟨RoundThirteen.admission_boundary.1,?_,?_⟩
  · rw [show strictCode=Strict.decodedNu from Strict.checkedDecode]
    decide +kernel
  · rw [Raw.same]
    exact RoundThirteen.admission_boundary.2.2 choice

#print axioms raw_nan_counterexample
end RoundFourteen
