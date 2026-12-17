import Participant
import IEANTN.Nodes.DudekPlatt.v3.Conclusions
open Real DudekPlatt.v3 Stability
set_option maxHeartbeats 3000000
namespace Reaudit
noncomputable abbrev pc := IEANTN.primeCounting
def Band := ∀ y : ℝ, exp 3400 ≤ y →
    mainTerm y + (-166)*y/log y^6 < pc y ∧ pc y < mainTerm y + 406*y/log y^6
def ErrorModel (f : ℝ → ℝ) := ∀ y : ℝ, exp 3400 ≤ y → |f y-pc y| ≤ 550*y/log y^6
noncomputable def score (f : ℝ → ℝ) (x : ℝ) :=
    log x ^ 6 / x ^ 2 * (exp 1*x/log x*f (x/exp 1) - f x ^ 2)
theorem core (input : Band) (f : ℝ → ℝ) (nn : ∀ y, 0 ≤ f y) (er : ErrorModel f)
    (x : ℝ) (hx : exp 3401 ≤ x) : 1/5 < score f x := by
  have pos : ∀ y : ℝ, 0 < y → 0 ≤ f y := fun y _ ↦ nn y
  have nr : ∀ y : ℝ, exp 3400 ≤ y → 0 ≤ f y := fun y _ ↦ nn y
  refine lt_trans (by norm_num) (benchmark (p := pc) (f := f) ?_ nr (by simpa [Budget, ErrorModel] using er) hx)
  intro y hy
  have hp : 0 < y := (exp_pos _).trans_le hy
  have hlog : 0 < log y := log_pos (lt_of_lt_of_le (one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<3400)) hy)
  have jj := input y hy
  norm_num [mainTerm, Finset.sum_range_succ, Nat.factorial] at jj
  simp only [F, Q]
  obtain ⟨h₁,h₂⟩ := jj
  have fac : 0 < log y^6/y := by positivity
  constructor
  · convert mul_lt_mul_of_pos_left h₁ fac using 1 <;> first | rfl | ring1 | (field_simp <;> ring1)
  · convert mul_lt_mul_of_pos_left h₂ fac using 1 <;> first | rfl | ring1 | (field_simp <;> ring1)
theorem consumer (input : Band) (f : ℝ → ℝ) (nn : ∀ y > 0, 0 ≤ f y)
    (er : ErrorModel f) (x : ℝ) (hx : exp 3401 ≤ x) : 1/5 < score f x := by
  let g : ℝ → ℝ := fun y ↦ if 0 < y then f y else 0
  have pos : ∀ y, 0 ≤ g y := by
    intro y
    unfold g
    split
    · exact nn y (by assumption)
    · exact le_rfl
  have close : ErrorModel g := by
    intro y hy
    simpa only [g, if_pos ((exp_pos _).trans_le hy)] using er y hy
  have h := core input g pos close x hx
  have hx' := (exp_pos _).trans_le hx
  simpa only [score, g, if_pos hx', if_pos (div_pos hx' (exp_pos 1))] using h
#print axioms consumer
end Reaudit
