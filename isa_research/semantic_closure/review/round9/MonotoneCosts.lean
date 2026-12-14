import WeightedMinimum

namespace RoundEight.WeightedCover
open RoundEight.MinimumCover FreshA64.Application
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem low_increases : StrictMono low := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide +kernel

private theorem low_elements : Finset.univ.image low=primes.toFinset := by decide +kernel

/-- The same backward-greedy pool minimizes every nondecreasing natural-valued per-prime
    cost simultaneously. Each competing pool supplies a different witness at least as
    large as the corresponding greedy prime. -/
theorem monotone_cost_optimum (cost : Nat → Nat) (mon : Monotone cost)
    (pool : Finset Nat) (cover : Covers pool) :
    (∑ p ∈ primes.toFinset, cost p) ≤ ∑ p ∈ pool, cost p := by
  obtain ⟨pick,member,increasing,inside⟩ := select_witnesses pool cover
  have subset : Finset.univ.image pick ⊆ pool := by
    intro q h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact member i
  calc
    (∑ p ∈ primes.toFinset, cost p) = ∑ i : Fin 454, cost (low i) := by
      rw [←low_elements,Finset.sum_image (fun _ _ _ _ eq => low_increases.injective eq)]
    _ ≤ ∑ i : Fin 454, cost (pick i) := Finset.sum_le_sum fun i _ => mon (inside i).1
    _ = ∑ p ∈ Finset.univ.image pick, cost p :=
      (Finset.sum_image (fun _ _ _ _ eq => increasing.injective eq)).symm
    _ ≤ ∑ p ∈ pool, cost p := Finset.sum_le_sum_of_subset subset

/-- At unit cost this recovers the cardinality minimum. At face value the original
    executable's primes exceed the minimum aggregate face value by 65,952. -/
theorem minimum_prime_sum : primes.toFinset.sum id=11341360 ∧
    expected.toFinset.sum id=11407312 ∧ ∀ pool, Covers pool → 11341360≤pool.sum id := by
  have alt : primes.toFinset.sum id=11341360 := by decide +kernel
  refine ⟨alt,by decide +kernel,?_⟩
  intro pool valid
  exact alt ▸ monotone_cost_optimum id monotone_id pool valid

#print axioms monotone_cost_optimum
#print axioms minimum_prime_sum
end RoundEight.WeightedCover
