/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationFFT3RecursiveSource
set_option autoImplicit false
namespace RHFrontier.PopulationFFT3RecursivePV.MutationTests
open RHFrontier.PopulationFFT3RecursivePV

/-! NATIVE_ASSISTED_REGRESSION_ONLY. These are ordinary executable regression
tests, not mathematical theorems, numerical leaves or source-first PV. This
module is deliberately excluded from every final mathematical proof import. -/
def cases : List (String × String × String) := [
  ("wrong_allowance", "+100ULL", "+20ULL"),
  ("short_input", "j >= 400ULL", "j >= 399ULL"),
  ("converter_high_overflow", "a[2ULL]>18ULL", "a[2ULL]>19ULL"),
  ("converter_start_index", "i=3ULL", "i=2ULL"),
  ("changed_expression_tree", "((first+second)+100ULL)", "(first+(second+100ULL))")]

#eval do
  for (name, before, after) in cases do
    if checkedSyntax (source.replace before after) program then
      throw <| IO.userError ("Mutation unexpectedly accepted: " ++ name)
    IO.println ("NATIVE_ASSISTED_REGRESSION_ONLY REJECT " ++ name)
  if !(checkedSyntax (source ++ "/* source mutation control */") program) then
    throw <| IO.userError "Supported trailing comment unexpectedly rejected"
  IO.println "NATIVE_ASSISTED_REGRESSION_ONLY ACCEPT trailing_comment"

end RHFrontier.PopulationFFT3RecursivePV.MutationTests
