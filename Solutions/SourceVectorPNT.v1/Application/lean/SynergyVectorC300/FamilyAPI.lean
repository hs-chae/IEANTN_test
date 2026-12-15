/- The independently kernel-checked U300 prefixes become proposals for exact
actual-source suffix execution. No program output is assumed correct. -/
import SynergyVectorC300.Budget
import SynergyVector300.Data
namespace SynergyVectorC300.FamilyAPI
open ScopedC ScopedC.Machine ScopedNumerical
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 100000
noncomputable section
abbrev total := SynergyVector300.Data.total
def c (i : Nat) (lo : Int) : ProofBox :=
  ⟨lo,(SourceMomentWordsV1.All.word i).1-21600*ProofBox.scale 128⟩
def d (i : Nat) (lo : Int) : ProofBox := ⟨lo,(SourceMomentWordsV1.All.word i).2⟩
abbrev ExactRow (i : Nat) : Prop := ∀cLo dLo : Int,
  Budget.run (total i) i (c i cLo) (d i dLo)=some
    (.continuing (Budget.afterProposed (total i) (total (i+1)) i (c i cLo) (d i dLo)))
theorem zero : total 0=⟨0,0⟩ := SynergyVector300.Data.zero
#print axioms zero
end
end SynergyVectorC300.FamilyAPI
