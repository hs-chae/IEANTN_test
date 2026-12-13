/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Memory
import UpstreamExample

namespace BinaryLCM.ExitCases
open Arm64

/-- Inputs outside PC-3273-D125 used to exercise the producer's other return paths. -/
structure Call where
  start : Word
  tail : Word
  denominator : Word
  capacity : Word

def caller (q : Call) : Cpu where
  pc := 0x400000
  mem := initialMemory
  os := ()
  regs := ⟨fun r => match r.toNat with
    | 0 => q.start | 1 => q.tail | 2 => q.denominator | 3 => q.capacity
    | 4 => 0x420008 | 30 => 0x410020 | _ => 0⟩

def observation (s : Cpu) : Word × Word × Word × Bool :=
  (s.pc, s.regs.regs 0, s.mem.read64 (slot 0), s.status == .Running)

def check (q : Call) (steps : Nat) (length first : Word) : Bool :=
  (UpstreamExample.walk steps (caller q)).map observation ==
    some (0x410020, length, first, true)

theorem check_sound {q steps length first} (ok : check q steps length first = true) :
    ∃ s : Cpu, Steps program (caller q) s ∧ observation s = (0x410020, length, first, true) := by
  unfold check at ok
  cases endState : UpstreamExample.walk steps (caller q) with
  | none => simp [endState] at ok
  | some s => exact ⟨s, UpstreamExample.walk_sound _ endState, by simpa [endState] using ok⟩

def suite : List (Call × Word × Word) :=
  [ (⟨10,10,125,1⟩, 0,0), (⟨5,20,2,0⟩, 0,0),
    (⟨5,20,0,1⟩, 0,0), (⟨5,20,0xffffffffffffffff,1⟩, 0,0),
    (⟨0,20,2,1⟩, 0,0), (⟨0x8000000000000000,0x8000000000000001,2,1⟩, 0,0),
    (⟨2,20,125,1⟩, 0,0), (⟨5,20,2,1⟩, 1,7), (⟨5,20,2,2⟩, 1,7) ]

/-- Native and emulator output are unnecessary in these checks. The final input returns
    one prime, then searches 10, 9 and 8 unsuccessfully above 7 and returns the prefix. -/
def steps : List Nat := [5, 6, 11, 11, 12, 15, 19, 37, 82]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem checks : suite.length = steps.length ∧
    (suite.zip steps).all (fun ((q, len, first), n) => check q n len first) = true := by
  decide +kernel

theorem returns {q : Call} {len first : Word} {n : Nat}
    (h : ((q, len, first), n) ∈ suite.zip steps) :
    ∃ s : Cpu, Steps program (caller q) s ∧ observation s = (0x410020, len, first, true) :=
  check_sound <| List.all_eq_true.mp checks.2 _ h

#print axioms returns

end BinaryLCM.ExitCases
