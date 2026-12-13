/- Reproduce Testing.Generators.cAlgorithmicSubroutineCases[0] at the pinned upstream.
   The little-endian assembler output is loaded at PC 0. The run stops at "done". -/
import Arm64.Trusted.ISA.Semantics

namespace BinaryLCM.UpstreamExample
open Arm64
abbrev Cpu := CpuState Unit Unit
def program : CpuProgram Unit Unit := {}
def gcdBytes : List Nat := [
  0xc1, 0x00, 0x00, 0xb4, 0x02, 0x08, 0xc1, 0x9a, 0x42, 0x80, 0x01, 0x9b, 0xe0, 0x03,
  0x01, 0xaa, 0xe1, 0x03, 0x02, 0xaa, 0xfb, 0xff, 0xff, 0x17, 0x1f, 0x20, 0x03, 0xd5]
def start : Cpu := {
  os := (), regs := ⟨fun r => if r = 0 then 1071 else if r = 1 then 462 else 0⟩,
  mem := Mem.ofFn (fun a => BitVec.ofNat 8 (gcdBytes[a.toNat]?.getD 0))
    (fun a => if a.toNat < 28 then some Perm.rx else none) }

def walk : Nat → Cpu → Option Cpu
  | 0, s => some s
  | n+1, s => do
    if s.status ≠ .Running then none else
      let ins ← program.fetchMem s.mem s.pc
      if ins = .system false 0#16 then none else walk n (execInstPure ins s)

theorem walk_sound (n : Nat) {s t : Cpu} (h : walk n s = some t) : Steps program s t := by
  induction n generalizing s with
  | zero => cases h; exact .refl _
  | succ n ih =>
    cases run : s.status with
    | Running =>
      cases f : program.fetchMem s.mem s.pc with
      | none => simp [walk, run, f] at h
      | some ins =>
        by_cases svc : ins = .system false 0#16
        · simp [walk, run, f, svc] at h
        · have hh : walk n (execInstPure ins s) = some t := by
            simpa [walk, run, f, svc] using h
          exact .step (.exec run f svc) (ih hh)
    | _ => simp [walk, run] at h

def result := walk 19 start

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private theorem executed : result.isSome = true := by decide
private def finalState : Cpu := result.get executed
theorem gcd_1071_462 : ∃ t : Cpu, Steps program start t ∧
    t.pc = 24#64 ∧ t.regs.regs 0#5 = 21#64 := by
  refine ⟨finalState, walk_sound 19 (Option.some_get executed).symm, ?_, ?_⟩ <;> decide

#print axioms gcd_1071_462
end BinaryLCM.UpstreamExample
