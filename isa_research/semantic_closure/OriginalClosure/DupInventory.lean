import OriginalClosure.DupApplication
import OriginalClosure.VectorInventory

namespace OriginalClosure.Dup
open FreshFP

def hits (im : Image) := ((RoundThirteen.wordStream im.text.toList).zipIdx).filterMap
  fun pair => if accepts pair.1 then some pair.2 else none

set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

theorem locations : hits fftProgram=[163] ∧ hits fftw=[] ∧ hits scalarProgram=[] ∧
    hits strictNu=[] ∧ hits nu=[] := by decide +kernel

theorem physical_site (im : Image) (i : Nat) (w : BitVec 32) (read : Scalar.wordAt im i=some w) :
    i∈hits im ↔ accepts w=true := by
  have loaded := (RoundThirteen.physical_word im i).trans read
  constructor
  · intro h
    obtain ⟨⟨v,j⟩,listed,keep⟩ := List.mem_filterMap.mp h
    simp only [List.mem_zipIdx_iff_getElem?] at listed
    by_cases yes : accepts v=true
    · obtain rfl : j=i := by simpa [yes] using keep
      obtain rfl := Option.some.inj (listed.symm.trans loaded)
      exact yes
    · simp [yes] at keep
  · intro ok
    apply List.mem_filterMap.mpr
    exact ⟨(w,i),List.mem_zipIdx_iff_getElem?.mpr loaded,by simp [ok]⟩

end OriginalClosure.Dup
