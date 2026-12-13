import SemanticFP.Normalize

namespace SemanticFP
open Arm

/-- Direct small-step transcription of FPRoundBase's first normalization loop. -/
inductive Raise : ℚ → ℤ → ℚ → ℤ → Prop
  | stop {m e} : 1 ≤ m → Raise m e m e
  | again {m e r f} : m < 1 → Raise (m*2) (e-1) r f → Raise m e r f

/-- Second loop, executed after the first. -/
inductive Lower : ℚ → ℤ → ℚ → ℤ → Prop
  | stop {m e} : m < 2 → Lower m e m e
  | again {m e r f} : 2 ≤ m → Lower (m/2) (e+1) r f → Lower m e r f

private theorem ppos (e : ℤ) : 0 < pow2 e := by unfold pow2; positivity
private theorem pd (e : ℤ) : pow2 (e-1) = pow2 e / 2 := zpow_sub₀ (by decide) _ _
private theorem pu (e : ℤ) : pow2 (e+1) = pow2 e * 2 := zpow_add_one₀ (by decide) _

theorem Raise.value {m e r f} (h : Raise m e r f) : r*pow2 f = m*pow2 e := by
  induction h with
  | stop => rfl
  | again _ _ ih => rw [ih,pd]; ring

theorem Lower.value {m e r f} (h : Lower m e r f) : r*pow2 f = m*pow2 e := by
  induction h with
  | stop => rfl
  | again _ _ ih => rw [ih,pu]; ring

theorem Raise.end_ge {m e r f} (h : Raise m e r f) : 1 ≤ r := by
  induction h with | stop x => exact x | again _ _ ih => exact ih

theorem Lower.interval {m e r f} (h : Lower m e r f) (lo : 1 ≤ m) : 1 ≤ r ∧ r < 2 := by
  induction h with
  | stop h => exact ⟨lo,h⟩
  | again guard _ ih => exact ih (by linarith)

theorem normalization_unique {m a b r f} (h : Raise m 0 a b) (q : Lower a b r f) :
    f = exponent m ∧ r = m / pow2 f := by
  have v := q.value.trans h.value
  have one : pow2 0 = 1 := by simp [pow2]
  rw [one,mul_one] at v
  have bounds := q.interval h.end_ge
  refine ⟨(exponent_of_binade ?_ ?_).symm,(eq_div_iff (ppos f).ne').2 v⟩
  · rw [←v]; simpa using mul_le_mul_of_nonneg_right bounds.1 (ppos f).le
  · rw [←v,pu]; simpa [mul_comm] using mul_lt_mul_of_pos_right bounds.2 (ppos f)

private theorem raise_count (n : ℕ) (m : ℚ) (e : ℤ)
    (lo : 1 ≤ m*2^n) (hi : m*2^n < 2) : Raise m e (m*2^n) (e-n) := by
  induction n generalizing m e with
  | zero => simpa using (Raise.stop (e:=e) (m:=m) (by simpa using lo))
  | succ n ih =>
    have P : 1 ≤ (2:ℚ)^n := one_le_pow₀ (by decide)
    have g : m < 1 := by
      by_contra! bad
      have x := mul_le_mul_of_nonneg_right bad (show (0:ℚ) ≤ 2^n by positivity)
      rw [pow_succ] at hi
      nlinarith
    have E : e-(↑(n+1):ℤ) = e-1-n := by omega
    have R : m*2^(n+1) = (m*2)*2^n := by rw [pow_succ]; ring
    rw [E,R]
    exact .again g (ih _ _ (R ▸ lo) (R ▸ hi))

private theorem lower_count (n : ℕ) (m : ℚ) (e : ℤ)
    (lo : (2:ℚ)^n ≤ m) (hi : m < 2^(n+1)) : Lower m e (m/2^n) (e+n) := by
  induction n generalizing m e with
  | zero => simpa using (Lower.stop (e:=e) (m:=m) (by simpa using hi))
  | succ n ih =>
    have P : 1 ≤ (2:ℚ)^n := one_le_pow₀ (by decide)
    have g : 2 ≤ m := by rw [pow_succ] at lo; linarith
    have E : e+(↑(n+1):ℤ) = e+1+n := by omega
    have R : m/2^(n+1) = (m/2)/2^n := by rw [pow_succ]; ring
    rw [E,R]
    apply Lower.again g
    apply ih
    · rw [pow_succ] at lo; linarith
    · rw [pow_succ _ (n+1)] at hi; linarith

theorem normalization_terminates (m : ℚ) (hm : 0 < m) :
    ∃ a b r f, Raise m 0 a b ∧ Lower a b r f := by
  have l := Int.zpow_log_le_self (b:=2) (by decide) hm
  have u := Int.lt_zpow_succ_log_self (b:=2) (by decide) m
  cases h : Int.log 2 m with
  | ofNat n =>
    rw [h] at l u
    simp only [Nat.cast_ofNat,Int.ofNat_eq_natCast,zpow_natCast] at l
    change m < (2:ℚ)^((n:ℤ)+1) at u
    rw [zpow_add_one₀ (by decide),zpow_natCast,← pow_succ] at u
    have one := (one_le_pow₀ (by decide : (1:ℚ) ≤ 2) (n:=n)).trans l
    exact ⟨m,0,_,_,.stop one,lower_count n m 0 l u⟩
  | negSucc n =>
    rw [h] at l u
    change (2:ℚ)^(-(↑(n+1):ℤ)) ≤ m at l
    change m < (2:ℚ)^(-(↑(n+1):ℤ)+1) at u
    rw [zpow_neg,zpow_natCast] at l
    rw [zpow_add_one₀ (by decide),zpow_neg,zpow_natCast] at u
    have pp : (0:ℚ) < 2^(n+1) := by positivity
    have lo : 1 ≤ m*2^(n+1) := by simpa using (inv_le_iff_one_le_mul₀ pp).mp l
    have hi : m*2^(n+1) < 2 := by rw [←lt_div_iff₀ pp]; simpa [div_eq_mul_inv,mul_comm] using u
    exact ⟨_,_,_,_,raise_count (n+1) m 0 lo hi,.stop hi⟩

end SemanticFP
