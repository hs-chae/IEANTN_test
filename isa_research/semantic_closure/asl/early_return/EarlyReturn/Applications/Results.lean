import EarlyReturn.Applications.Machines

namespace EarlyReturn.Applications
open FreshFP

theorem folded_nu_value (c : Caller) :
    ∃ s, Image.«FreshFP.nuExecution».run c = some s ∧
      (vread s 0).run c = some 0x3ea54461706c938b ∧ s.pc = nuReturn ∧ s.bytes = [] :=
  ⟨nuFinal,folded_nu c,nuD0 c,nuPC,nuNoStores⟩

theorem folded_fftw_values (c : Caller) :
    ∃ s, (Image.«FreshFP.finished» fftw 26).run c = some s ∧
      (outputReads fftw s 17).run c = some fftwExpected.toList ∧ s.pc = returnPC :=
  ⟨fftwFinal,folded_fftw c,fftwCoefficients c,fftwPC⟩

end EarlyReturn.Applications
