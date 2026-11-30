/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheThetaTrace
import ButheThetaPost
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.ThetaPV.Execution

theorem chunk_append {a b f n : Nat} {input middle output : Nat × Nat}
    (first : chunk a f n input = some middle)
    (second : chunk b (f-a) (n+a) middle = some output) :
    chunk (a+b) f n input = some output := by
  induction a generalizing f n input with
  | zero =>
    simp only [chunk, Option.some.injEq] at first
    subst input
    simpa using second
  | succ a ih =>
    cases f with
    | zero => simp [chunk] at first
    | succ f =>
      simp only [chunk] at first
      split at first
      next good =>
        have nextF : (f+1)-(a+1) = f-a := by omega
        have nextN : n+(a+1) = n+1+a := by omega
        rw [nextF,nextN] at second
        have rest := ih first second
        simpa only [show a+1+b = (a+b)+1 by omega, chunk, good, ite_true] using rest
      next => contradiction

end ButheRepair.ThetaPV.Execution

namespace ButheRepair.ThetaPV.Post
open Model

theorem extend {n len : Nat} {st : Nat × Nat} (hn : 0 < n)
    (valid : ∀ m, 2 ≤ m → m < n → cell m (ledger m) = true)
    (state : st = ledger (n-1)) (run : block len n st = true) :
    ∀ m, 2 ≤ m → m < n+len → cell m (ledger m) = true := by
  subst st
  intro m hm hM
  by_cases old : m < n
  · exact valid m hm old
  · exact block_spec len n hn run m (by omega) hM

end ButheRepair.ThetaPV.Post
