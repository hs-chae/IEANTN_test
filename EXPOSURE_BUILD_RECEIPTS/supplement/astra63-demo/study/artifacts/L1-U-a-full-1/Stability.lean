import Mathlib
open Finset

def hits (a d p : ℕ) := (range d).filter (fun i => p ∣ a+i)

theorem spacing {a d p k : ℕ} (hp : 0 < p) (hk : d ≤ k*p) :
    (hits a d p).card ≤ k := by
  rw [← card_range k]
  apply card_le_card_of_injOn (fun i => i / p)
  · intro i hi
    obtain ⟨h, _⟩ := mem_filter.mp hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr ((mem_range.mp h).trans_le hk))
  · intro i hi j hj e
    have m : i % p = j % p := Nat.ModEq.add_left_cancel' a
      ((Nat.mod_eq_zero_of_dvd (mem_filter.mp hi).2).trans
        (Nat.mod_eq_zero_of_dvd (mem_filter.mp hj).2).symm)
    change i / p = j / p at e
    calc
      i = i % p + p * (i / p) := (Nat.mod_add_div i p).symm
      _ = j := by rw [m,e,Nat.mod_add_div]

theorem block (a d : ℕ) (S : Finset ℕ) (k : ℕ → ℕ)
    (hp : ∀ p ∈ S, 0 < p) (hk : ∀ p ∈ S, d ≤ k p*p) :
    d ≤ ((range d).filter (fun i => ∀ p ∈ S, ¬p ∣ a+i)).card + ∑ p ∈ S, k p := by
  let bad := S.biUnion (hits a d)
  have e : (range d).filter (fun i => ∀ p ∈ S, ¬p ∣ a+i) = range d \ bad := by
    ext i
    by_cases hi : i < d <;> simp [bad, hits, hi]
  have h : ((range d) ∩ bad).card ≤ ∑ p ∈ S, k p :=
    (card_le_card inter_subset_right).trans
      (card_biUnion_le.trans (sum_le_sum fun p h => spacing (hp p h) (hk p h)))
  rw [e]
  have q := card_sdiff_add_card_inter (range d) bad
  rw [card_range] at q
  omega

theorem transfer_end {n t A D E r f c : ℝ}
    (ht : 0 < t) (hn : t ≤ n)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hs : D+E < t)
    (hc : c ≤ A-(D+E)-A*(D+E)/t)
    (hr : 1-D/n < r)
    (hf : (1-E/n)*(1+A/n) ≤ f) :
    1+c/n < r*f := by
  have np := ht.trans_le hn
  have rp : 0 < 1-D/n := sub_pos.mpr ((div_lt_one np).mpr (by linarith))
  have ep : 0 < 1-E/n := sub_pos.mpr ((div_lt_one np).mpr (by linarith))
  have ap : 0 < 1+A/n := by positivity
  calc
    _ ≤ 1+(A-(D+E)-A*(D+E)/n)/n := by
      have h := div_le_div_of_nonneg_left (show 0 ≤ A*(D+E) by positivity) ht hn
      gcongr
      linarith
    _ = (1-(D+E)/n)*(1+A/n) := by ring
    _ ≤ (1-D/n)*((1-E/n)*(1+A/n)) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ ap.le
      rw [add_div]
      nlinarith [mul_nonneg (div_nonneg hd np.le) (div_nonneg he np.le)]
    _ < r*f := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hr hf rp.le ((mul_pos ep ap).trans_le hf)

noncomputable def coeff (R T B d : ℝ) : ℝ :=
  let A := 3/(R^2+R/T)+(1-1/B)/2
  let H := B*d*R^6/T+3*R
  A-H-A*H/T^2

theorem benchmark :
    0.36 < coeff 1.01 9968 16 9 ∧ 0.26 < coeff 1.01 9968 8 100 := by
  norm_num [coeff]

#print axioms block
#print axioms transfer_end
#print axioms benchmark
