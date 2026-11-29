/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiModel
set_option autoImplicit false
namespace RHFrontier.FinitePsiPV.CheckModel
open Model

abbrev State := Nat × Nat

def step (n : Nat) (state : State) : State :=
  let p := primePowerBase n
  if p > 0 then (state.1 + logLower p, state.2 + 1) else state

def prefixState : Nat → State
  | 0 => (0, 0)
  | n + 1 => step (n + 1) (prefixState n)

def lower (n : Nat) : Nat := (prefixState n).1

def upper (n : Nat) : Nat := lower n + 896 * (prefixState n).2

def leftMilli (n : Nat) : Nat := (upper n - 1000000000 * n + 999999) / 1000000

def rightMilli (n : Nat) : Nat :=
  (1000000000 * (n + 1) - lower n + 999999) / 1000000

/-- This Boolean includes the guards that precede the C multiplications.
Natural subtraction is exactly the C conditional nonnegative difference. -/
def cell (n : Nat) (state : State) : Bool :=
  if n < 101 then true else
    let lo := state.1
    let hi := lo + 896 * state.2
    let ml := (hi - 1000000000 * n + 999999) / 1000000
    let mr := (1000000000 * (n + 1) - lo + 999999) / 1000000
    decide (ml ≤ 2000000) && decide (mr ≤ 2000000) &&
      decide ((10 * ml)^2 ≤ 8033^2 * n) &&
      decide ((10 * mr)^2 ≤ 8033^2 * (n + 1))

/-- Pure arithmetic projection of the streamed source loop, including both
endpoint checks. A failure stops immediately, just as in the C program. -/
def checkLoop : Nat → Nat → State → Bool
  | 0, _, _ => true
  | fuel + 1, n, state =>
      let next := step n state
      cell n next && checkLoop fuel (n + 1) next

end RHFrontier.FinitePsiPV.CheckModel
