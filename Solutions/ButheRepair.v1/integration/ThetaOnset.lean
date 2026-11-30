/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ThetaEventGeometry
import ButheRealThetaCounter

/-! The rebuilt counterexample excludes every proposed onset below 1427.
This lower obstruction is unconditional. Sufficiency from 1427 is a separate
finite-program and high-range obligation, not assumed here. -/
namespace ButheRepair.Onset
open Real EventGeometry

theorem no_earlier_onset (a : ℝ) (ha : a < 1427) :
    ¬ (∀ x : ℝ, a ≤ x → x ≤ 10 ^ (19 : ℕ) →
      x - Chebyshev.theta x ≤ (195 / 100 : ℝ) * sqrt x) := by
  intro h
  obtain ⟨x, hax, _, hxb, hbad⟩ :=
    onset_obstruction RHFrontier.PNT.ButheRealCounter.counterexample ha
  have hlarge : x ≤ (10 : ℝ) ^ (19 : ℕ) := by
    have : (1427 : ℝ) ≤ 10 ^ (19 : ℕ) := by norm_num
    exact hxb.le.trans this
  exact (not_lt_of_ge (h x hax hlarge)) hbad

#print axioms no_earlier_onset

end ButheRepair.Onset
