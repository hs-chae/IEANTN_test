/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import Init

namespace BinaryLCM

abbrev Word := BitVec 64
abbrev Store := Word × Word

/-- Live integer registers and flags of the compiled leaf. The PC is a word index;
    41 denotes the caller's return address. Architectural memory is modeled by the ISA. -/
structure Fast where
  pc : Nat
  x0 : Word
  x1 : Word
  x2 : Word
  x3 : Word
  x4 : Word
  x8 : Word
  x9 : Word
  x10 : Word
  x11 : Word
  x12 : Word
  x13 : Word
  c : Bool
  z : Bool
  deriving DecidableEq, Repr

namespace Fast

def cmp (s : Fast) (pc : Nat) (a b : Word) : Fast :=
  { s with pc, c := decide (b ≤ a), z := a == b }

/-- One instruction of the image, with unsigned word operations, indexed by its
    decoded location. Its agreement with architectural execution is proved separately. -/
def next (s : Fast) : Fast :=
  match s.pc with
  | 0 => { s with pc := 1, x8 := s.x0 }
  | 1 => cmp s 2 s.x0 s.x1
  | 2 => { s with pc := 3, x0 := 0 }
  | 3 => { s with pc := if s.c then 40 else 4 }
  | 4 => { s with pc := if s.x3 == 0 then 40 else 5 }
  | 5 => { s with pc := 6, x0 := 0 }
  | 6 => { s with pc := 7, x9 := s.x2 + 1 }
  | 7 => { s with pc := 8, x10 := 0xffffffffffffffff }
  | 8 => cmp s 9 s.x9 2
  | 9 => { s with pc := if s.c then 10 else 40 }
  | 10 => { s with pc := if s.x8 == 0 then 40 else 11 }
  | 11 => { s with pc := 12,
                   x11 := BitVec.ofNat 64 (s.x9.toNat * s.x8.toNat / 2^64) }
  | 12 => cmp s 13 0 s.x11
  | 13 => { s with pc := if s.z then 14 else 40 }
  | 14 => { s with pc := 15, x11 := s.x8 * s.x9 + s.x10 }
  | 15 => { s with pc := 16, x11 := s.x11 / s.x2 }
  | 16 => cmp s 17 s.x8 s.x11
  | 17 => { s with pc := if s.c then 40 else 18 }
  | 18 => cmp s 19 s.x11 4
  | 19 => { s with pc := if s.c then 20 else 33 }
  | 20 => { s with pc := 21, x12 := 2 }
  | 21 => { s with pc := 22, x13 := s.x11 / s.x12 }
  | 22 => { s with pc := 23, x13 := s.x11 - s.x13 * s.x12 }
  | 23 => { s with pc := if s.x13 == 0 then 29 else 24 }
  | 24 => { s with pc := 25, x12 := s.x12 + 1 }
  | 25 => { s with pc := 26, x13 := s.x11 / s.x12 }
  | 26 => cmp s 27 s.x12 s.x13
  | 27 => { s with pc := if !s.c || s.z then 21 else 28 }
  | 28 => { s with pc := 33 }
  | 29 => { s with pc := 30, x11 := s.x11 - 1 }
  | 30 => cmp s 31 s.x8 s.x11
  | 31 => { s with pc := if s.c then 32 else 18 }
  | 32 => { s with pc := 40 }
  | 33 => cmp s 34 s.x11 s.x1
  | 34 => { s with pc := 35 }
  | 35 => { s with pc := 36, x0 := s.x0 + 1 }
  | 36 => { s with pc := if s.c then 40 else 37 }
  | 37 => cmp s 38 s.x0 s.x3
  | 38 => { s with pc := 39, x8 := s.x11 }
  | 39 => { s with pc := if s.c then 40 else 8 }
  | 40 => { s with pc := 41 }
  | _ => s

def emit (s : Fast) : Option Store :=
  if s.pc == 34 then some (s.x4 + (s.x0 <<< 3), s.x11) else none

/-- Guards required to interpret this run's word arithmetic as natural arithmetic.
    MADD uses all-ones as −1; its modular addition implements an exact decrement.
    For STR the whole eight-byte word must fit in the supplied output buffer. -/
def arithmeticOK (s : Fast) : Bool :=
  match s.pc with
  | 6 => decide (s.x2.toNat + 1 < 2^64)
  | 14 => decide (0 < s.x8.toNat * s.x9.toNat ∧ s.x8.toNat * s.x9.toNat < 2^64)
            && (s.x10 == 0xffffffffffffffff)
  | 15 => s.x2 != 0
  | 21 | 25 => s.x12 != 0
  | 22 => decide (s.x13.toNat * s.x12.toNat ≤ s.x11.toNat)
  | 24 => decide (s.x12.toNat + 1 < 2^64)
  | 29 => s.x11 != 0
  | 34 => decide (s.x0.toNat < s.x3.toNat ∧ s.x0.toNat < 512 ∧
                   s.x4.toNat + 8 * s.x0.toNat + 7 < 2^64)
  | 35 => decide (s.x0.toNat + 1 < 2^64)
  | _ => true

def initial : Fast :=
  ⟨0, 3273, 89693, 125, 512, 0x420008, 0, 0, 0, 0, 0, 0, false, true⟩

end Fast

/-- Finite instruction path with the exact chronological stores made along the way. -/
inductive Trace : Fast → List Store → Fast → Prop
  | done (s) : Trace s [] s
  | step {s t writes} (active : s.pc < 41 ∧ s.arithmeticOK = true) (rest : Trace s.next writes t) :
      Trace s (s.emit.toList ++ writes) t

end BinaryLCM
