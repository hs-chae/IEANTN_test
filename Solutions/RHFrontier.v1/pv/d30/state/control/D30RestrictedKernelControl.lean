/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import D30PostAllCells
set_option autoImplicit false
namespace RHFrontier.D30.KernelControl
open Real
open Psi2

noncomputable def coefficient : ℝ := 712121/1000000

private theorem nat_difference (a b : Nat) :
    (a:ℝ)-b ≤ ((a-b:Nat):ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    have hh : (a:ℝ) ≤ b := by exact_mod_cast (by omega : a ≤ b)
    linarith

private theorem ceil100 (a : Nat) : a ≤ 100*((a+99)/100) := by
  omega

private theorem sqrt_le_of_sq (m n g : Nat) (h : m*m ≤ (g*g)*n) :
    (m:ℝ) ≤ (g:ℝ) * √(n:ℝ) := by
  have hR : (m:ℝ)*(m:ℝ) ≤ ((g:ℝ)*(g:ℝ))*(n:ℝ) := by exact_mod_cast h
  have hsq : ((g:ℝ) * √(n:ℝ))^2 = ((g:ℝ)*(g:ℝ))*(n:ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [hsq, pow_two]
  exact hR

theorem endpoints_of_enclosure {n : Nat} {words : Nat × Nat}
    (hn : 2 ≤ n) (hN : n ≤ 12000)
    (enclosure : (words.1:ℝ) ≤ 1000000000*Chebyshev.psi n ∧
      1000000000*Chebyshev.psi n ≤ (words.1:ℝ)+320*(words.2:ℝ))
    (post : RHFrontier.D30.Postprocess.passes n words = true) :
    Chebyshev.psi n - (n:ℝ) ≤ coefficient * √(n:ℝ) ∧
    ((n:ℝ)+1) - Chebyshev.psi n ≤ coefficient * √((n:ℝ)+1) := by
  let U := words.1 + 320*words.2
  let A := 1000000000*n
  let B := 1000000000*(n+1)
  simp only [RHFrontier.D30.Postprocess.passes, Bool.and_eq_true, decide_eq_true_eq] at post
  have hl := sqrt_le_of_sq _ _ _ post.1
  have hr := sqrt_le_of_sq _ _ _ post.2
  push_cast at hl hr
  have hpl := enclosure.1
  have hpu : 1000000000 * Chebyshev.psi n ≤ (U:ℝ) := by
    dsimp [U]; push_cast; exact enclosure.2
  have hdl := nat_difference U A
  have hdr := nat_difference B words.1
  have hcl : ((U-A:Nat):ℝ) ≤ 100*(leftMilli n words:ℝ) := by
    exact_mod_cast ceil100 (U-A)
  have hcr : ((B-words.1:Nat):ℝ) ≤ 100*(rightMilli n words:ℝ) := by
    exact_mod_cast ceil100 (B-words.1)
  dsimp [A] at hdl
  dsimp [B] at hdr
  push_cast at hdl hdr
  dsimp [coefficient]
  constructor <;> linarith

/-- Matched kernel-only control: the same ledger integers, logarithm budgets,
finite predicates and real domain, without any source-correspondence or C-run premise. -/
theorem psi_0712121 {x : ℝ} (hx : 2000 ≤ x) (hX : x < 12001) :
    |Chebyshev.psi x-x| ≤ (712121/1000000:ℝ)*√x := by
  let n := ⌊x⌋₊
  have h0 : 0 ≤ x := by linarith
  have h1 : 2000 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have h2 : n < 12001 := (Nat.floor_lt h0).2 (by exact_mod_cast hX)
  have post := RHFrontier.D30.Postprocess.all_cells n h1 (by omega)
  have enclosure := ledger_spec n (by omega : n ≤ 12000)
  have endpoints := endpoints_of_enclosure (by omega) (by omega) enclosure post
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  exact Psi2.floor_endpoint_transfer (by positivity) (Nat.floor_le h0)
    (Nat.lt_floor_add_one x).le (Chebyshev.psi_nonneg n)
    (by norm_num [coefficient]) endpoints.1 endpoints.2
end RHFrontier.D30.KernelControl

#print axioms RHFrontier.D30.KernelControl.endpoints_of_enclosure
#print axioms RHFrontier.D30.KernelControl.psi_0712121
