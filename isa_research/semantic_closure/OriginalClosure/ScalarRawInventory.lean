import OriginalClosure.ScalarRawWords

namespace OriginalClosure.Scalar.Raw
open FreshFP Float64

/-- Preserve every precision value in the class diagram; empty source fields are wildcards. -/
def rawDiagram (op : BinOp) := FPControl.diagram ((diagram op).map fun (hi,len,name,bits) =>
  (hi,len,name,if bits.isEmpty then String.ofList (List.replicate len '.') else bits)) []

def base : BinOp → Nat | .add => 0x1e202800 | .sub => 0x1e203800 | .mul => 0x1e200800 | .div => 0x1e201800

set_option cbv.maxSteps 2000000
theorem precision_masks (op : BinOp) : (rawDiagram op).map (fun d => (d.code.mask,d.code.value))=some (0xff20fc00,base op) := by
  cases op <;> cbv

def broad (op : BinOp) (w : BitVec 32) : Bool := w.toNat &&& 0xff20fc00 == base op
def hits (im : Image) (op : BinOp) := ((RoundThirteen.wordStream im.text.toList).zipIdx).filterMap
  fun pair => if broad op pair.1 then some pair.2 else none
def counts (im : Image) := ([.add,.sub,.mul,.div] : List BinOp).map fun op => (hits im op).length

set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

theorem actual_counts : counts fftProgram=[64,63,49,0] ∧ counts scalarProgram=[64,63,67,0] ∧
    counts strictNu=[23,2,23,17] ∧ counts fftw=[0,0,0,0] ∧ counts FreshFP.nu=[0,0,0,0] := by decide +kernel

def full (im : Image) (op : BinOp) := (RoundThirteen.wordStream im.text.toList).all fun w =>
  !broad op w || decide (which w=some op)

theorem all_double (op : BinOp) : full fftProgram op=true ∧ full scalarProgram op=true ∧
    full strictNu op=true ∧ full fftw op=true ∧ full FreshFP.nu op=true := by cases op <;> decide +kernel

theorem admitted_precision {im : Image}
    (image : im=fftProgram ∨ im=scalarProgram ∨ im=strictNu ∨ im=fftw ∨ im=FreshFP.nu)
    (op : BinOp) (i : Nat) (w : BitVec 32) (read : wordAt im i=some w) (family : broad op w=true) :
    physical op w ∧ decode (some w)=some (op,(r w 0).val,(r w 5).val,(r w 16).val) := by
  obtain ⟨a,b,c,d,e⟩ := all_double op
  have every : full im op=true := by rcases image with rfl|rfl|rfl|rfl|rfl <;> assumption
  have atWord := (RoundThirteen.physical_word im i).trans read
  have cls := List.all_eq_true.mp every w (List.mem_of_getElem? atWord)
  have ok : which w=some op := by simpa [family] using cls
  exact ⟨(which_iff w op).mp ok,by simp [decode,ok]⟩

end OriginalClosure.Scalar.Raw
