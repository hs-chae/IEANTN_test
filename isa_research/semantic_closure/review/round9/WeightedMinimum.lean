import WeightedCover

namespace RoundEight.WeightedCover
open RoundSeven RoundEight.MinimumCover
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Number of distinct nonfactor pairs the sparse trial verifier needs for this prime. -/
def weight (q : Nat) := (required q).length

private theorem weight_mono : Monotone weight := by
  intro a b order
  have sub : required a ⊆ required b := by
    intro d present
    obtain ⟨square,prime⟩ := required_iff.mp present
    exact required_iff.mpr ⟨square.trans order,prime⟩
  have distinct : (required a).Nodup := List.Nodup.filter _ List.nodup_range
  exact distinct.length_le_of_subset sub

private def boundary (i : Fin 455) := (primes++[90410])[i.val]!
def low (i : Fin 454) := boundary i.castSucc
def high (i : Fin 454) := boundary i.succ

private theorem boundary_increases : StrictMono boundary := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide +kernel

private theorem domain : ∀ i : Fin 454,
    3273*126 ≤ 125*high i ∧ 125*high i<89693*126 := by decide +kernel

/-- For the real point x=125*high/126, every possible prime witness lies in [low, high).
    The finite check excludes every prime strictly above x and below low. -/
private def clearBefore (a b : Nat) :=
  let start := 125*b/126+1
  (List.range (a-start)).all fun k => RoundEight.MinimumCover.composite (start+k)

private theorem clear_before : ∀ i : Fin 454, clearBefore (low i) (high i)=true := by decide +kernel

private theorem low_le (i : Fin 454) {q : Nat} (prime : Nat.Prime q)
    (above : 125*high i<126*q) : low i≤q := by
  by_contra! below
  have clear := clear_before i
  simp only [clearBefore,List.all_eq_true,List.mem_range] at clear
  have gap : q-(125*high i/126+1)<low i-(125*high i/126+1) := by omega
  have composite := MinimumCover.composite_sound (clear _ gap)
  have eq : 125*high i/126+1+(q-(125*high i/126+1))=q := by omega
  rw [eq] at composite
  exact composite prime

theorem excluded_integers : (∑ i : Fin 454, (low i-(125*high i/126+1)))=3362 := by decide +kernel

private theorem total : (∑ i : Fin 454, weight (low i))=15213 := by decide +kernel

/-- Every cover selects one witness in each of 454 mutually disjoint bands. The selected
    witnesses dominate the backward greedy primes pointwise. -/
theorem select_witnesses (pool : Finset Nat) (cover : Covers pool) :
    ∃ f : Fin 454 → Nat, (∀ i, f i∈pool) ∧ StrictMono f ∧ ∀ i, low i≤f i ∧ f i<high i := by
  have chooseOne (i : Fin 454) : ∃ q ∈ pool, low i≤q ∧ q<high i := by
    obtain ⟨lo,hi⟩ := domain i
    have lo' : (3273:ℝ)*126≤125*(high i:ℝ) := by exact_mod_cast lo
    have hi' : (125:ℝ)*(high i:ℝ)<89693*126 := by exact_mod_cast hi
    obtain ⟨q,mem,p,below,above⟩ := cover (125*(high i:ℝ)/126) (by linarith) (by linarith)
    have le : (125:ℝ)*high i<126*q := by linarith
    have lt : (q:ℝ)<high i := by linarith
    exact ⟨q,mem,low_le i p (by exact_mod_cast le),by exact_mod_cast lt⟩
  choose f member inside using chooseOne
  have increasing : StrictMono f := by
    intro i j lt
    have ord : i.succ≤j.castSucc := by
      change i.val+1≤j.val
      exact lt
    exact lt_of_lt_of_le (inside i).2 ((boundary_increases.monotone ord).trans (inside j).1)
  exact ⟨f,member,increasing,inside⟩

theorem cardinal_lower (pool : Finset Nat) (cover : Covers pool) : 454≤pool.card := by
  obtain ⟨f,member,increasing,_⟩ := select_witnesses pool cover
  let pick (i : Fin 454) : {x // x∈pool} := ⟨f i,member i⟩
  have inj : Function.Injective pick := fun _ _ eq => increasing.injective (congrArg Subtype.val eq)
  simpa using Fintype.card_le_of_injective pick inj

/-- Minimum over all finite witness pools, even if they contain primes never returned by
    PrimeCover. The cost of a witness is its number of required prime-divisor trials. -/
theorem weighted_lower (pool : Finset Nat) (cover : Covers pool) : 15213≤∑ q ∈ pool, weight q := by
  obtain ⟨f,member,increasing,inside⟩ := select_witnesses pool cover
  have subset : Finset.univ.image f ⊆ pool := by
    intro q h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact member i
  calc
    15213 = ∑ i : Fin 454, weight (low i) := total.symm
    _ ≤ ∑ i : Fin 454, weight (f i) := Finset.sum_le_sum fun i _ => weight_mono (inside i).1
    _ = ∑ q ∈ Finset.univ.image f, weight q :=
      (Finset.sum_image (fun _ _ _ _ eq => increasing.injective eq)).symm
    _ ≤ ∑ q ∈ pool, weight q := Finset.sum_le_sum_of_subset subset

theorem weighted_optimum : Covers primes.toFinset ∧ (∑ q ∈ primes.toFinset, weight q)=15213 ∧
    ∀ pool, Covers pool → (∑ q ∈ primes.toFinset, weight q)≤∑ q ∈ pool, weight q := by
  have size : (∑ q ∈ primes.toFinset, weight q)=15213 := by decide +kernel
  exact ⟨covers,size,fun pool h => size ▸ weighted_lower pool h⟩

#print axioms cardinal_lower
#print axioms weighted_optimum
end RoundEight.WeightedCover
