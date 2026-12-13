/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.FixedTrace

namespace BinaryLCM
open Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-- Five AAPCS64 input registers; flags and all live scratch registers are arbitrary. -/
def entry (scratch : Fast) : Fast :=
  { scratch with pc := 0, x0 := 3273, x1 := 89693, x2 := 125, x3 := 512, x4 := 0x420008 }

/-- Register snapshots of the straight prefix. Symbolic fields range over all caller
    values. Each transition between rows is checked by reduction of the same instruction
    evaluator used throughout the certificate. -/
private def boot (r : Fast) : Nat → Fast
  | 0 => entry r
  | 1 => ⟨1,3273,89693,125,512,4325384,3273,r.x9,r.x10,r.x11,r.x12,r.x13,r.c,r.z⟩
  | 2 => ⟨2,3273,89693,125,512,4325384,3273,r.x9,r.x10,r.x11,r.x12,r.x13,false,false⟩
  | 3 => ⟨3,0,89693,125,512,4325384,3273,r.x9,r.x10,r.x11,r.x12,r.x13,false,false⟩
  | 4 => ⟨4,0,89693,125,512,4325384,3273,r.x9,r.x10,r.x11,r.x12,r.x13,false,false⟩
  | 5 => ⟨5,0,89693,125,512,4325384,3273,r.x9,r.x10,r.x11,r.x12,r.x13,false,false⟩
  | 6 => ⟨6,0,89693,125,512,4325384,3273,r.x9,r.x10,r.x11,r.x12,r.x13,false,false⟩
  | 7 => ⟨7,0,89693,125,512,4325384,3273,126,r.x10,r.x11,r.x12,r.x13,false,false⟩
  | 8 => ⟨8,0,89693,125,512,4325384,3273,126,18446744073709551615,r.x11,r.x12,r.x13,false,false⟩
  | 9 => ⟨9,0,89693,125,512,4325384,3273,126,18446744073709551615,r.x11,r.x12,r.x13,true,false⟩
  | 10 => ⟨10,0,89693,125,512,4325384,3273,126,18446744073709551615,r.x11,r.x12,r.x13,true,false⟩
  | 11 => ⟨11,0,89693,125,512,4325384,3273,126,18446744073709551615,r.x11,r.x12,r.x13,true,false⟩
  | 12 => ⟨12,0,89693,125,512,4325384,3273,126,18446744073709551615,0,r.x12,r.x13,true,false⟩
  | 13 => ⟨13,0,89693,125,512,4325384,3273,126,18446744073709551615,0,r.x12,r.x13,true,true⟩
  | 14 => ⟨14,0,89693,125,512,4325384,3273,126,18446744073709551615,0,r.x12,r.x13,true,true⟩
  | 15 => ⟨15,0,89693,125,512,4325384,3273,126,18446744073709551615,412397,r.x12,r.x13,true,true⟩
  | 16 => ⟨16,0,89693,125,512,4325384,3273,126,18446744073709551615,3299,r.x12,r.x13,true,true⟩
  | 17 => ⟨17,0,89693,125,512,4325384,3273,126,18446744073709551615,3299,r.x12,r.x13,false,false⟩
  | 18 => ⟨18,0,89693,125,512,4325384,3273,126,18446744073709551615,3299,r.x12,r.x13,false,false⟩
  | 19 => ⟨19,0,89693,125,512,4325384,3273,126,18446744073709551615,3299,r.x12,r.x13,true,false⟩
  | 20 => ⟨20,0,89693,125,512,4325384,3273,126,18446744073709551615,3299,r.x12,r.x13,true,false⟩
  | 21 => ⟨21,0,89693,125,512,4325384,3273,126,18446744073709551615,3299,2,r.x13,true,false⟩
  | 22 => ⟨22,0,89693,125,512,4325384,3273,126,18446744073709551615,3299,2,1649,true,false⟩
  | _ => entry r

private theorem boot_trace (r : Fast) : Trace (entry r) [] (boot r 22) := by
  apply quiet_step (s := boot r 0) (t := boot r 1) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 1) (t := boot r 2) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 2) (t := boot r 3) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 3) (t := boot r 4) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 4) (t := boot r 5) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 5) (t := boot r 6) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 6) (t := boot r 7) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 7) (t := boot r 8) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 8) (t := boot r 9) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 9) (t := boot r 10) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 10) (t := boot r 11) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 11) (t := boot r 12) (of_decide_eq_true rfl) rfl rfl
  · simp only [boot, Fast.next]; congr 1 <;> decide +kernel
  apply quiet_step (s := boot r 12) (t := boot r 13) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 13) (t := boot r 14) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 14) (t := boot r 15) (of_decide_eq_true rfl)
  · simp only [boot, Fast.arithmeticOK]
    decide +kernel
  · rfl
  · simp only [boot, Fast.next]; congr 1 <;> decide +kernel
  apply quiet_step (s := boot r 15) (t := boot r 16) (of_decide_eq_true rfl) rfl rfl
  · simp only [boot, Fast.next]; congr 1 <;> decide +kernel
  apply quiet_step (s := boot r 16) (t := boot r 17) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 17) (t := boot r 18) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 18) (t := boot r 19) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 19) (t := boot r 20) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 20) (t := boot r 21) (of_decide_eq_true rfl) rfl rfl rfl
  apply quiet_step (s := boot r 21) (t := boot r 22) (of_decide_eq_true rfl) rfl rfl
  · simp only [boot, Fast.next]; congr 1 <;> decide +kernel
  exact .done _

/-- Full returned trace for every choice of live scratch registers and entry flags. -/
theorem entry_trace (scratch : Fast) : Trace (entry scratch) stores returned := by
  have first : Trace (boot Fast.initial 22) [w0] s1 :=
    replay_sound (as := [.instructions 6, .divisorEdges 54, .instructions 15])
      (by decide +kernel)
  exact ((boot_trace scratch).append first).append afterFirst

end BinaryLCM
