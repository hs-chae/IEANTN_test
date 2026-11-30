/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheThetaVerified
import ButheThetaPostVerified
import ButheThetaMath
import FinitePsiEndpointCells
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.ThetaPV.Consumer
open Real Model

theorem deficit_from_squares {A B C : Nat} (cap : B ≤ 12000)
    (cells : ∀ n, A ≤ n → n ≤ B →
      (rightUnits n (ledger n))^2 ≤ C^2*(n+1))
    {x : Real} (lo : (A : Real) ≤ x) (hi : x < (B : Real)+1) :
    x - Chebyshev.theta x ≤ ((C : Real)/100000)*Real.sqrt x := by
  have positive : 0 ≤ x := (Nat.cast_nonneg A).trans lo
  have lowerFloor : A ≤ ⌊x⌋₊ := Nat.le_floor lo
  have upperFloor : ⌊x⌋₊ ≤ B := by
    by_contra bad
    have next : (B : Real)+1 ≤ (⌊x⌋₊ : Real) := by
      exact_mod_cast (show B+1 ≤ ⌊x⌋₊ by omega)
    have floorBound := Nat.floor_le positive
    linarith
  have realLower := (ledger_bounds ⌊x⌋₊ (upperFloor.trans cap)).1
  have lowerTheta : ((ledger ⌊x⌋₊).1 : Real)/1000000000 ≤ Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_theta_coe_floor]
    linarith only [realLower]
  have normalized := RHFrontier.PNT.normalized_right_endpoint positive
    (Nat.lt_floor_add_one x).le
    (by positivity : 0 < (⌊x⌋₊ : Real)+1)
    (by positivity : 0 ≤ ((ledger ⌊x⌋₊).1 : Real)/1000000000)
    (right_budget ⌊x⌋₊ C (ledger ⌊x⌋₊) (cells _ lowerFloor upperFloor))
  exact (sub_le_sub_left lowerTheta x).trans normalized

theorem theta_le_self {x : Real} (lo : 2 ≤ x) (hi : x < 12001) :
    Chebyshev.theta x ≤ x := by
  have positive : 0 ≤ x := by linarith
  have lowerFloor : 2 ≤ ⌊x⌋₊ := Nat.le_floor lo
  have upperFloor : ⌊x⌋₊ ≤ 12000 := by
    by_contra bad
    have next : (12001 : Real) ≤ (⌊x⌋₊ : Real) := by
      exact_mod_cast (show 12001 ≤ ⌊x⌋₊ by omega)
    have floorBound := Nat.floor_le positive
    linarith
  have bounds := ledger_bounds ⌊x⌋₊ upperFloor
  have word := Post.sign (Post.Verified.all_cells ⌊x⌋₊ lowerFloor upperFloor)
  have wordR : ((ledger ⌊x⌋₊).1 : Real) + 896*((ledger ⌊x⌋₊).2 : Real) ≤
      1000000000*(⌊x⌋₊ : Real) := by exact_mod_cast word
  calc
    Chebyshev.theta x = Chebyshev.theta (⌊x⌋₊ : Real) :=
      Chebyshev.theta_eq_theta_coe_floor x
    _ ≤ (⌊x⌋₊ : Real) := by linarith only [bounds.2,wordR]
    _ ≤ x := Nat.floor_le positive

theorem abs_from_squares {A B C : Nat} (onset : 2 ≤ A) (cap : B ≤ 12000)
    (cells : ∀ n, A ≤ n → n ≤ B →
      (rightUnits n (ledger n))^2 ≤ C^2*(n+1))
    {x : Real} (lo : (A : Real) ≤ x) (hi : x < (B : Real)+1) :
    |Chebyshev.theta x - x| ≤ ((C : Real)/100000)*Real.sqrt x := by
  have onsetR : (2 : Real) ≤ (A : Real) := by exact_mod_cast onset
  have capR : (B : Real) ≤ 12000 := by exact_mod_cast cap
  have thetaBound := theta_le_self (onsetR.trans lo) (by linarith only [hi,capR])
  have deficit := deficit_from_squares cap cells lo hi
  rw [abs_of_nonpos (sub_nonpos.mpr thetaBound)]
  linarith only [deficit]



theorem theta_upper_195 {x : Real} (lo : 1427 ≤ x) (hi : x < 12001) :
    x - Chebyshev.theta x ≤ (195/100 : Real)*Real.sqrt x := by
  have result := deficit_from_squares (A := 1427) (B := 12000) (C := 195000)
    (by decide)
    (fun n hn hN => source_square_195
      (Verified.all_cells n (by omega) hN) hn) lo (by norm_num only [Nat.cast_ofNat]; linarith only [hi])
  simpa only [Nat.cast_ofNat, show (195000 : Real)/100000 = (195/100 : Real) by norm_num] using result

theorem theta_upper_196363 {x : Real} (lo : 1423 ≤ x) (hi : x < 12001) :
    x - Chebyshev.theta x ≤ (196363/100000 : Real)*Real.sqrt x := by
  exact deficit_from_squares (A := 1423) (B := 12000) (C := 196363)
    (by decide)
    (fun n hn hN => source_square_196363
      (Verified.all_cells n (by omega) hN) hn) lo (by norm_num only [Nat.cast_ofNat]; linarith only [hi])

theorem theta_abs_179 {x : Real} (lo : 2657 ≤ x) (hi : x < 3000) :
    |Chebyshev.theta x - x| ≤ (179/100 : Real)*Real.sqrt x := by
  have result := abs_from_squares (A := 2657) (B := 2999) (C := 179000)
    (by decide) (by decide)
    (fun n hn hN => Post.square_179
      (Post.Verified.all_cells n (by omega) (by omega)) hn (by omega))
    lo (by norm_num only [Nat.cast_ofNat]; linarith only [hi])
  simpa only [Nat.cast_ofNat, show (179000 : Real)/100000 = (179/100 : Real) by norm_num] using result

theorem theta_abs_182 {x : Real} (lo : 3000 ≤ x) (hi : x < 3200) :
    |Chebyshev.theta x - x| ≤ (182/100 : Real)*Real.sqrt x := by
  have result := abs_from_squares (A := 3000) (B := 3199) (C := 182000)
    (by decide) (by decide)
    (fun n hn hN => Post.square_182
      (Post.Verified.all_cells n (by omega) (by omega)) hn (by omega))
    lo (by norm_num only [Nat.cast_ofNat]; linarith only [hi])
  simpa only [Nat.cast_ofNat, show (182000 : Real)/100000 = (182/100 : Real) by norm_num] using result

theorem theta_abs_190 {x : Real} (lo : 3200 ≤ x) (hi : x < 3400) :
    |Chebyshev.theta x - x| ≤ (190/100 : Real)*Real.sqrt x := by
  have result := abs_from_squares (A := 3200) (B := 3399) (C := 190000)
    (by decide) (by decide)
    (fun n hn hN => Post.square_190
      (Post.Verified.all_cells n (by omega) (by omega)) hn (by omega))
    lo (by norm_num only [Nat.cast_ofNat]; linarith only [hi])
  simpa only [Nat.cast_ofNat, show (190000 : Real)/100000 = (190/100 : Real) by norm_num] using result

theorem theta_abs_195_from3400 {x : Real} (lo : 3400 ≤ x) (hi : x ≤ 12000) :
    |Chebyshev.theta x - x| ≤ (195/100 : Real)*Real.sqrt x := by
  have result := abs_from_squares (A := 3400) (B := 12000) (C := 195000)
    (by decide) (by decide)
    (fun n hn hN => source_square_195
      (Verified.all_cells n (by omega) hN) (by omega)) lo (by norm_num only [Nat.cast_ofNat]; linarith only [hi])
  simpa only [Nat.cast_ofNat, show (195000 : Real)/100000 = (195/100 : Real) by norm_num] using result

theorem prime_left_21 (n : Nat) (prime : Nat.Prime n)
    (lo : 1000 ≤ n) (hi : n ≤ 12000) :
    (n : Real) - Chebyshev.theta (n-1 : Nat) ≤ (21/10 : Real)*Real.sqrt n := by
  have checked := source_square_left_21 (Verified.all_cells n (by omega) hi) lo prime
  have result := left_budget n 210000 (ledger (n-1)) checked
  have lower := (ledger_bounds (n-1) (by omega)).1
  have result' : (n : Real) - ((ledger (n-1)).1 : Real)/1000000000 ≤
      (21/10 : Real)*Real.sqrt n := by
    simpa only [Nat.cast_ofNat, show (210000 : Real)/100000 = (21/10 : Real) by norm_num] using result
  linarith only [result',lower]

def SourceAccepted : Prop :=
  GoldbachDirect.Correspondence.SourceSyntaxCorresponds source program ∧
    RH080Next.ScalarHost.mainOutput program (fun f => Execution.call 13000 f []) = some [0]

theorem source_first_package_195 {x : Real} (lo : 1427 ≤ x) (hi : x < 12001) :
    SourceAccepted ∧ x - Chebyshev.theta x ≤ (195/100 : Real)*Real.sqrt x :=
  ⟨Verified.source_main,theta_upper_195 lo hi⟩

theorem source_first_theta_195 {x : Real} (lo : 1427 ≤ x) (hi : x < 12001) :
    x - Chebyshev.theta x ≤ (195/100 : Real)*Real.sqrt x :=
  (source_first_package_195 lo hi).2

#print axioms theta_upper_195
#print axioms theta_upper_196363
#print axioms theta_abs_179
#print axioms theta_abs_182
#print axioms theta_abs_190
#print axioms theta_abs_195_from3400
#print axioms prime_left_21
#print axioms source_first_package_195
#print axioms source_first_theta_195
end ButheRepair.ThetaPV.Consumer
