/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheThetaGridFull
import ButheThetaSignedSourceAPI
import ThetaExactFinite
import ButhePrimeLeft

/-! All-real finite source-first repair through10^7. The retained C state at
12000 is the starting enclosure. The source-first count/moment/log providers
and kernel chord/tangent postprocessing transport it across the entire grid. -/
namespace ButheRepair.Finite
open Real BlockChain Coefficient

theorem initial_band : PrefixBand 12000 11840485572386 11840486860834 := by
  have bounds := ThetaPV.Model.ledger_bounds 12000 (by omega)
  rw [ThetaPV.Verified.source_state12000.2.2] at bounds
  norm_num at bounds
  constructor <;> linarith only [bounds.1, bounds.2]

theorem final_band : PrefixBand 10000000 9995179151743396 9995180211789339 :=
  ThetaGrid.full_segment.advance initial_band

theorem grid_signed {x : ℝ} (hx : 12000 ≤ x) (hX : x ≤ (10 : ℝ)^7) :
    (1/20 : ℝ)*sqrt x ≤ x-Chebyshev.theta x ∧
      x-Chebyshev.theta x ≤ (39/20 : ℝ)*sqrt x := by
  apply ThetaGrid.full_segment.cover initial_band x hx
  norm_num at hX ⊢
  exact hX

theorem theta_upper_195 {x : ℝ} (hx : 1427 ≤ x) (hX : x ≤ (10 : ℝ)^7) :
    x-Chebyshev.theta x ≤ (39/20 : ℝ)*sqrt x := by
  by_cases early : x ≤ 12000
  · simpa only [show (195/100 : ℝ) = 39/20 by norm_num] using
      ThetaPV.SourceAPI.theta_upper_195 hx (by linarith only [early])
  · exact (grid_signed (le_of_not_ge early) hX).2

theorem theta_lower_005 {x : ℝ} (hx : 1000 ≤ x) (hX : x ≤ (10 : ℝ)^7) :
    (1/20 : ℝ)*sqrt x ≤ x-Chebyshev.theta x := by
  by_cases early : x ≤ 12000
  · exact ThetaPV.Signed.SourceAPI.theta_lower_005 hx (by linarith only [early])
  · exact (grid_signed (le_of_not_ge early) hX).1

theorem theta_le_self {x : ℝ} (hx : 1000 ≤ x) (hX : x ≤ (10 : ℝ)^7) :
    Chebyshev.theta x ≤ x := by
  have h := theta_lower_005 hx hX
  linarith only [h, sqrt_nonneg x]

theorem theta_strict_optimum {x : ℝ} (hx : 1423 ≤ x) (hX : x ≤ (10 : ℝ)^7) :
    x-Chebyshev.theta x < leftObstruction1427*sqrt x := by
  apply ExactFinite.extend_strict (T := (10 : ℝ)^7) (c := 39/20) (by norm_num)
    (by linarith only [ExactFinite.optimum_bracket.1]) _ hx hX
  exact fun _ => theta_upper_195

theorem exact_optimum :
    (∀ x : ℝ, 1423 ≤ x → x ≤ (10 : ℝ)^7 →
      x-Chebyshev.theta x < leftObstruction1427*sqrt x) ∧
    (∀ c : ℝ, (∀ x : ℝ, 1423 ≤ x → x ≤ (10 : ℝ)^7 →
      x-Chebyshev.theta x ≤ c*sqrt x) → leftObstruction1427 ≤ c) :=
  ⟨fun _ => theta_strict_optimum, fun _ => ExactFinite.least_coefficient (by norm_num)⟩

theorem least_onset :
    (∀ x : ℝ, 1427 ≤ x → x ≤ (10 : ℝ)^7 →
      x-Chebyshev.theta x ≤ (39/20 : ℝ)*sqrt x) ∧
    (∀ a : ℝ, a < 1427 → ∃ x : ℝ, a ≤ x ∧ x ≤ (10 : ℝ)^7 ∧
      (39/20 : ℝ)*sqrt x < x-Chebyshev.theta x) := by
  refine ⟨fun _ => theta_upper_195, ?_⟩
  intro a ha
  obtain ⟨x,hax,hx,bad⟩ := ExactFinite.finite_least_onset.2 a ha
  refine ⟨x,hax,hx.trans (by norm_num),?_⟩
  simpa only [show (195/100 : ℝ) = 39/20 by norm_num] using bad

/-- The all-real cap controls the prime-left limit directly; no extra log(q)
allowance is needed. The actual source prefix checks handle primes≤12000. -/
theorem prime_left_strict_21 {q : ℕ} (hq : Nat.Prime q) (hlo : 1000 < q)
    (hhi : (q : ℝ) ≤ (10 : ℝ)^7) :
    (q : ℝ)-IEANTN.primeThetaLeft q < (21/10 : ℝ)*sqrt q := by
  by_cases early : q ≤ 12000
  · simpa only [Analytic.thetaLeft_eq_prev hq] using
      ThetaPV.Signed.SourceAPI.prime_left_strict_21 q hq (by omega) early
  · have hqR : (12000 : ℝ) < q := by exact_mod_cast (lt_of_not_ge early)
    have prev : ((q-1 : ℕ) : ℝ) = (q : ℝ)-1 := by
      rw [Nat.cast_sub hq.one_le, Nat.cast_one]
    have left : (q : ℝ)-IEANTN.primeThetaLeft q ≤ (39/20 : ℝ)*sqrt q := by
      apply Coefficient.bound_at_open_cell_limit (a := (q : ℝ)-1) (by linarith)
      intro x hx hX
      have heq := Analytic.theta_eq_left_cell hq (by simpa only [prev] using hx) hX
      simpa only [heq] using theta_upper_195 (by linarith only [hx,hqR])
        (hX.le.trans hhi)
    have hp : 0 < sqrt (q : ℝ) := sqrt_pos.mpr (by exact_mod_cast hq.pos)
    linarith only [left,hp]

#print axioms initial_band
#print axioms final_band
#print axioms grid_signed
#print axioms theta_upper_195
#print axioms theta_lower_005
#print axioms theta_le_self
#print axioms theta_strict_optimum
#print axioms exact_optimum
#print axioms least_onset
#print axioms prime_left_strict_21
end ButheRepair.Finite
