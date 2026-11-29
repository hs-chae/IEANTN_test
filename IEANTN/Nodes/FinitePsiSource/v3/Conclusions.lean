/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.NumberTheory.Chebyshev

/-! Restricted postcondition of the actual initialized intermediate words of the
unchanged two-term C source. Kernel postprocessing is new; the C checker and its
printed .8032351 output are unchanged. This is not a full .712121 band below2000. -/
namespace FinitePsiSource.v3
open Real

def psi_0712121 : Prop := ∀ x : ℝ, 2000 ≤ x → x < 12001 →
  |Chebyshev.psi x - x| ≤ (712121 / 1000000 : ℝ) * sqrt x

end FinitePsiSource.v3
