import Participant
import IEANTN.Nodes.DudekPlatt.v3.Conclusions
open Real DudekPlatt.v3 Stability
set_option maxHeartbeats 3000000
namespace Reaudit
noncomputable abbrev pc := IEANTN.primeCounting
def Band := ∀ y : ℝ, exp 4096 ≤ y →
    mainTerm y + (112)*y/log y^6 < pc y ∧ pc y < mainTerm y + 129*y/log y^6
def ErrorModel (f : ℝ → ℝ) := ∀ y : ℝ, exp 4096 ≤ y → |f y-pc y| ≤ 950*y/log y^6
noncomputable def score (f : ℝ → ℝ) (x : ℝ) :=
    log x ^ 6 / x ^ 2 * (exp 1*x/log x*f (x/exp 1) - f x ^ 2)
theorem core (input : Band) (f : ℝ → ℝ) (nn : ∀ y, 0 ≤ f y) (er : ErrorModel f)
    (x : ℝ) (hx : exp 4097 ≤ x) : 1/5 < score f x := by
  have pos : ∀ y : ℝ, 0 < y → 0 ≤ f y := fun y _ ↦ nn y
  have nr : ∀ y : ℝ, exp 4096 ≤ y → 0 ≤ f y := fun y _ ↦ nn y
  have prime_eq : primes = pc := by
    funext y
    simp [pc, IEANTN.primeCounting, primes, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  refine lt_trans (by norm_num) (benchmark ?_ (f := f) ⟨nn,by rw [prime_eq]; exact er⟩ hx)
  intro y hy
  have hp : 0 < y := (exp_pos _).trans_le hy
  have hlog : 0 < log y := log_pos (lt_of_lt_of_le (one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<4096)) hy)
  have jj := input y hy
  norm_num [mainTerm, Finset.sum_range_succ, Nat.factorial] at jj
  simp only [S, prime_eq]
  obtain ⟨h₁,h₂⟩ := jj
  constructor
  · convert h₁ using 1 <;> ring
  · convert h₂ using 1 <;> ring
theorem consumer (input : Band) (f : ℝ → ℝ) (nn : ∀ y > 0, 0 ≤ f y)
    (er : ErrorModel f) (x : ℝ) (hx : exp 4097 ≤ x) : 1/5 < score f x := by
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
