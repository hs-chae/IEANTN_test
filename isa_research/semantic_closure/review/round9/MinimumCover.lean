import WeightedMinimum

namespace RoundEight.MinimumCover
open Arm64 FreshTransfer FreshA64.Application
set_option maxRecDepth 65536

/-- The actual returned pool is a minimum-cardinality cover even when the competitor may
    choose any primes, including primes which never occur in the executable's output. -/
def returnedPool (s : State) : Finset Nat :=
  Finset.univ.image fun i : Fin 454 => (s.mem.read64 (FreshA64.Application.slot i.val).toBitVec).toNat

theorem returned_minimizes (p : Program) (s : State) (entry : Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, RoundSix.First p s f tr ∧ Covers (returnedPool f) ∧ (returnedPool f).card=454 ∧
      ∀ other, Covers other → (returnedPool f).card≤other.card := by
  obtain ⟨f,tr,first,_,all⟩ := RoundSeven.sparse_cover p s entry running grants
  have witnesses : Covers (returnedPool f) := by
    intro x lo hi
    obtain ⟨i,_,prime,below,above⟩ := all lo hi
    exact ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,prime,below,above⟩
  have cap : (returnedPool f).card≤454 := by
    simpa only [returnedPool,Finset.card_univ,Fintype.card_fin] using (Finset.card_image_le
      (s:=Finset.univ) (f:=fun i : Fin 454 => (f.mem.read64 (FreshA64.Application.slot i.val).toBitVec).toNat))
  have size := Nat.le_antisymm cap (WeightedCover.cardinal_lower _ witnesses)
  exact ⟨f,tr,first,witnesses,size,fun other valid => size.trans_le (WeightedCover.cardinal_lower other valid)⟩

#print axioms returned_minimizes
end RoundEight.MinimumCover
