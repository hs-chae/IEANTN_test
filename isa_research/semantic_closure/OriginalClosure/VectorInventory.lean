import OriginalClosure.VectorTables

namespace OriginalClosure.Vector
open FreshFP

def halfTag : Form → Nat | .add => 0x0e401400 | .mul => 0x2e401c00

def halfDiagram : Form → Option FPControl.Diagram
  | .add => FPControl.diagram VectorXML.halfClassAdd VectorXML.halfEncodingAdd
  | .mul => FPControl.diagram VectorXML.halfClassMul VectorXML.halfEncodingMul

set_option cbv.maxSteps 2000000
theorem half_masks (f : Form) :
    (halfDiagram f).map (fun d => (d.code.mask,d.code.value))=some (0xbfe0fc00,halfTag f) := by
  cases f <;> cbv

/-- Includes FP16, 2S, 4S, 2D, and reserved size/Q combinations before any operand check. -/
def broad (f : Form) (w : BitVec 32) : Bool :=
  (w.toNat &&& 0xbfa0fc00 == tag f) || (w.toNat &&& 0xbfe0fc00 == halfTag f)

def hits (im : Image) (f : Form) := ((RoundThirteen.wordStream im.text.toList).zipIdx).filterMap
  fun pair => if broad f pair.1 then some pair.2 else none

set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

theorem vector_sites : hits fftProgram .add=[141] ∧
    hits fftProgram .mul=[139,140,180,181,182,183,190,191,193,194] := by decide +kernel

theorem absent_elsewhere (f : Form) : hits fftw f=[] ∧ hits scalarProgram f=[] ∧ hits strictNu f=[] ∧ hits nu f=[] := by
  cases f <;> decide +kernel

theorem physical_site (im : Image) (f : Form) (i : Nat) (w : BitVec 32)
    (read : Scalar.wordAt im i=some w) : i∈hits im f ↔ broad f w=true := by
  have loaded := (RoundThirteen.physical_word im i).trans read
  constructor
  · intro h
    obtain ⟨⟨v,j⟩,listed,keep⟩ := List.mem_filterMap.mp h
    simp only [List.mem_zipIdx_iff_getElem?] at listed
    by_cases yes : broad f v=true
    · obtain rfl : j=i := by simpa [yes] using keep
      obtain rfl := Option.some.inj (listed.symm.trans loaded)
      exact yes
    · simp [yes] at keep
  · intro ok
    exact List.mem_filterMap.mpr ⟨(w,i),by simpa only [List.mem_zipIdx_iff_getElem?] using loaded,by simp [ok]⟩

private def allDouble (im : Image) (f : Form) := (RoundThirteen.wordStream im.text.toList).all
  fun w => !broad f w || physical f w

private theorem all_vector_double (f : Form) : allDouble fftProgram f=true := by cases f <;> decide +kernel

theorem covers_precisions (f : Form) (i : Nat) (w : BitVec 32) (read : Scalar.wordAt fftProgram i=some w)
    (site : broad f w=true) : ∃ d n m, w=pack f d n m := by
  have loaded := (RoundThirteen.physical_word fftProgram i).trans read
  have all := (List.all_eq_true.mp (all_vector_double f)) w (List.mem_of_getElem? loaded)
  exact (physical_image f w).mp (by simpa [site] using all)

end OriginalClosure.Vector
