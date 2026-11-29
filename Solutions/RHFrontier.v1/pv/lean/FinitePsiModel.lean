/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib
set_option autoImplicit false
namespace RHFrontier.FinitePsiPV.Model

/-- The C inner loop repeatedly removes the first divisor; `fuel` is a
proof-side termination budget. Accepted calls use more than the input size. -/
def stripFactors : Nat → Nat → Nat → Nat
  | 0, n, _ => n
  | fuel + 1, n, p =>
      if n % p = 0 then stripFactors fuel (n / p) p else n

/-- Same branch order and quotient guard as the actual C prime-power routine.
Only inputs `n >= 2` and starting divisor `p >= 2` are in the intended domain. -/
def primePowerLoop : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, n, p =>
      if p ≤ n / p then
        if n % p = 0 then
          if stripFactors (n + 1) n p = 1 then p else 0
        else primePowerLoop fuel n (p + 1)
      else n

def primePowerBase (n : Nat) : Nat :=
  if n < 2 then 0 else primePowerLoop (n + 1) n 2

/-- Integer arithmetic appearing in the actual 14-term C logarithm loop. -/
def atanhLoop : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, total => 2 * total
  | fuel + 1, z, term, j, total =>
      atanhLoop fuel z ((term * z / 1000000000) * z / 1000000000)
        (j + 1) (total + term / (2 * j + 1))

def atanhLower (z : Nat) : Nat := atanhLoop 14 z z 0 0

def binaryScale : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, power, exponent => (power, exponent)
  | fuel + 1, n, power, exponent =>
      if 2 * power ≤ n then binaryScale fuel n (2 * power) (exponent + 1)
      else (power, exponent)

def logLower (n : Nat) : Nat :=
  let pe := binaryScale (n + 1) n 1 0
  pe.2 * atanhLower 333333333 +
    atanhLower (1000000000 * (n - pe.1) / (n + pe.1))

end RHFrontier.FinitePsiPV.Model
