/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheThetaConsumer
set_option autoImplicit false
namespace ButheRepair.ThetaPV.SourceAPI
open Real

/-- One concrete verified source provider, including its actual main output.
The lower-level mathematical contracts consume its checked source-body traces;
local absolute bounds additionally use the retained-state kernel postprocessing. -/
def FiniteOutput : Prop :=
  Consumer.SourceAccepted ∧
  (∀ x : Real, 1427 ≤ x → x < 12001 →
    x - Chebyshev.theta x ≤ (195/100 : Real)*Real.sqrt x) ∧
  (∀ x : Real, 1423 ≤ x → x < 12001 →
    x - Chebyshev.theta x ≤ (196363/100000 : Real)*Real.sqrt x) ∧
  (∀ n : Nat, Nat.Prime n → 1000 ≤ n → n ≤ 12000 →
    (n : Real) - Chebyshev.theta (n-1 : Nat) ≤ (21/10 : Real)*Real.sqrt n) ∧
  (∀ x : Real, 2657 ≤ x → x < 3000 →
    |Chebyshev.theta x - x| ≤ (179/100 : Real)*Real.sqrt x) ∧
  (∀ x : Real, 3000 ≤ x → x < 3200 →
    |Chebyshev.theta x - x| ≤ (182/100 : Real)*Real.sqrt x) ∧
  (∀ x : Real, 3200 ≤ x → x < 3400 →
    |Chebyshev.theta x - x| ≤ (190/100 : Real)*Real.sqrt x) ∧
  (∀ x : Real, 3400 ≤ x → x ≤ 12000 →
    |Chebyshev.theta x - x| ≤ (195/100 : Real)*Real.sqrt x)

theorem actual_output : FiniteOutput :=
  ⟨Verified.source_main,
    fun _ => Consumer.theta_upper_195,
    fun _ => Consumer.theta_upper_196363,
    Consumer.prime_left_21,
    fun _ => Consumer.theta_abs_179,
    fun _ => Consumer.theta_abs_182,
    fun _ => Consumer.theta_abs_190,
    fun _ => Consumer.theta_abs_195_from3400⟩

theorem theta_upper_195 {x : Real} (lo : 1427 ≤ x) (hi : x < 12001) :
    x - Chebyshev.theta x ≤ (195/100 : Real)*Real.sqrt x :=
  actual_output.2.1 x lo hi

theorem theta_upper_196363 {x : Real} (lo : 1423 ≤ x) (hi : x < 12001) :
    x - Chebyshev.theta x ≤ (196363/100000 : Real)*Real.sqrt x :=
  actual_output.2.2.1 x lo hi

theorem prime_left_21 (n : Nat) (prime : Nat.Prime n) (lo : 1000 ≤ n) (hi : n ≤ 12000) :
    (n : Real) - Chebyshev.theta (n-1 : Nat) ≤ (21/10 : Real)*Real.sqrt n :=
  actual_output.2.2.2.1 n prime lo hi

theorem theta_abs_179 {x : Real} (lo : 2657 ≤ x) (hi : x < 3000) :
    |Chebyshev.theta x - x| ≤ (179/100 : Real)*Real.sqrt x :=
  actual_output.2.2.2.2.1 x lo hi

theorem theta_abs_182 {x : Real} (lo : 3000 ≤ x) (hi : x < 3200) :
    |Chebyshev.theta x - x| ≤ (182/100 : Real)*Real.sqrt x :=
  actual_output.2.2.2.2.2.1 x lo hi

theorem theta_abs_190 {x : Real} (lo : 3200 ≤ x) (hi : x < 3400) :
    |Chebyshev.theta x - x| ≤ (190/100 : Real)*Real.sqrt x :=
  actual_output.2.2.2.2.2.2.1 x lo hi

theorem theta_abs_195_from3400 {x : Real} (lo : 3400 ≤ x) (hi : x ≤ 12000) :
    |Chebyshev.theta x - x| ≤ (195/100 : Real)*Real.sqrt x :=
  actual_output.2.2.2.2.2.2.2 x lo hi

#print axioms actual_output
#print axioms theta_upper_195
#print axioms theta_upper_196363
#print axioms prime_left_21
#print axioms theta_abs_179
#print axioms theta_abs_182
#print axioms theta_abs_190
#print axioms theta_abs_195_from3400
end ButheRepair.ThetaPV.SourceAPI
