import FreshFP.NuImage
import FreshFP.FFTW

namespace FreshFP

def nuReturn : UInt64 := 0x430010
def nuEntry : Patch := ⟨nu.textBase,[(30,nuReturn)],[],[]⟩
def nuExecution := runTo nu nuReturn 3 nuEntry
def nuFinal := nuExecution.closed.getD nuEntry

theorem nuReturned (c : Caller) : nuExecution.run c = some nuFinal :=
  run_of_closed (by decide +kernel) c

theorem nuD0 (c : Caller) : (vread nuFinal 0).run c = some 0x3ea54461706c938b :=
  run_of_closed (by decide +kernel) c

theorem nuReference : nuExpected = #[0x3ea54461706c938b] := by decide +kernel
theorem nuPC : nuFinal.pc = nuReturn := by decide +kernel
theorem nuNoStores : nuFinal.bytes = [] := by decide +kernel

theorem nuMemoryFrame (c : Caller) (a : UInt64) :
    postMem nu nuFinal c a = postMem nu nuEntry c a := by rw [postMem, nuNoStores]; rfl

theorem nuRegEffects : nuFinal.regs = [(8,0x420000),(30,nuReturn)] ∧
    nuFinal.vecs = [(0,0x3ea54461706c938b)] := by decide +kernel

end FreshFP
