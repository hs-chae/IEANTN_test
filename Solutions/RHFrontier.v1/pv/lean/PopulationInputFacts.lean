/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationAffineData
import Mathlib.Data.Fintype.Pi
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace RHFrontier.PopulationFFT.InputFacts
open RHFrontier.Population

theorem encoded_length : Data.encoded.length = 400 := of_decide_eq_true rfl

theorem encoded_all_fit :
    Data.encoded.all (fun x => decide (x < 2 * Data.scale)) = true :=
  of_decide_eq_true rfl

theorem encoded_fit (j : Fin 400) : Data.encodedNode j.val < 2 * Data.scale :=
  (of_decide_eq_true (p := ∀ k : Fin 400, Data.encodedNode k.val < 2 * Data.scale) rfl) j

#print axioms encoded_length
#print axioms encoded_all_fit
#print axioms encoded_fit
end RHFrontier.PopulationFFT.InputFacts
