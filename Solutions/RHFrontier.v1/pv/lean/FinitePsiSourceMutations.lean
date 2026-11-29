/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiEndpointSource
set_option autoImplicit false
namespace RHFrontier.FinitePsiEndpointPV.MutationTests
open RHFrontier.FinitePsiEndpointPV

/-! NATIVE_ASSISTED_REGRESSION_ONLY. These are ordinary executable regression
tests, not mathematical theorems, numerical leaves or source-first PV. This
module is deliberately excluded from every final mathematical proof import. -/
def cases : List (String × String × String) := [
  ("wrong_coefficient", "8033ULL", "8032ULL"),
  ("short_range", "12000ULL", "11999ULL"),
  ("bad_prime_square_guard", "p <= (n / p)", "p < (n / p)"),
  ("missing_log_term", "j < 14ULL", "j < 13ULL"),
  ("changed_overflow_guard", "ml > 2000000ULL", "ml > 2000001ULL")]

#eval do
  for (name, before, after) in cases do
    if checkedSyntax (source.replace before after) program then
      throw <| IO.userError ("Mutation unexpectedly accepted: " ++ name)
    IO.println ("NATIVE_ASSISTED_REGRESSION_ONLY REJECT " ++ name)
  if !(checkedSyntax (source ++ "/* source mutation control */") program) then
    throw <| IO.userError "Supported trailing comment unexpectedly rejected"
  IO.println "NATIVE_ASSISTED_REGRESSION_ONLY ACCEPT trailing_comment"

end RHFrontier.FinitePsiEndpointPV.MutationTests
