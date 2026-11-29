/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research
-/
import IEANTN.Vocabulary.ReciprocalMertens
namespace BFKNWReciprocal.v1
open Real IEANTN.ReciprocalMertens IEANTN.SignedArithmetic
/-- Literal BFKNW2608.01498v1,Prop15,Eq59--63,PDF13,all x≥2.
J1/J2 retain actual zero multiplicities and both ordinate signs. This is an
explicit literature input, not a proved analytic theorem or new axiom. -/
def prop_15 : Prop := ∀ x : ℝ, 2 ≤ x →
  |lambda x - log (log x) - mertensConstant| ≤
    |Chebyshev.theta x - x| / (x * log x) +
      ((log x + 1) / (log x) ^ 2) * J1 x +
      ((log x + 4) / (log x) ^ 3) * J2 x + remainder x
end BFKNWReciprocal.v1
