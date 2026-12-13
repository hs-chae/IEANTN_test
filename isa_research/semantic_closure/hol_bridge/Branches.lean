import DeepMind
namespace HOLBridge.DeepMind
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def branchWord (link : Bool) (u : BitVec 26) : BitVec 32 :=
  (if link then 0b100101#6 else 0b000101#6) ++ u

def branchOffset (u : BitVec 26) : BitVec 64 := u.signExtend 64 <<< 2

theorem branchWord_nat (link : Bool) (u : BitVec 26) :
    (branchWord link u).toNat = (if link then 2483027968 else 335544320) + u.toNat := by
  unfold branchWord
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt u.isLt]
  cases link <;> rfl

theorem branchWord_all (link : Bool) (w : BitVec 32) :
    w.extractLsb' 26 6 = (if link then 0b100101#6 else 0b000101#6) ↔
      ∃ u, w = branchWord link u := by
  constructor
  · intro hi
    exact ⟨w.extractLsb' 0 26, by
      unfold branchWord
      rw [← hi]
      exact (@BitVec.extractLsb'_append_extractLsb' 6 26 w).symm⟩
  · rintro ⟨u, rfl⟩
    exact BitVec.extractLsb'_append_eq_left

theorem branchOffset_nat (u : BitVec 26) :
    (branchOffset u).toNat = if u.toNat < 33554432 then 4*u.toNat
      else 18446744073441116160 + 4*u.toNat := by
  have lim := u.isLt
  simp only [branchOffset, BitVec.toNat_shiftLeft, BitVec.toNat_signExtend, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq, BitVec.msb_eq_decide]
  split <;> split <;> simp_all <;> omega

theorem branchOffset_signed (u : BitVec 26) :
    (branchOffset u).toInt = if u.toNat < 33554432 then ((4 * u.toNat : Nat) : Int)
      else ((4 * u.toNat : Nat) : Int) - 268435456 := by
  have lim := u.isLt
  rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, branchOffset_nat]
  split <;> simp_all <;> omega

private theorem badPrefix (hi : BitVec 6) (u : BitVec 26) (mask value : BitVec 32)
    (h : hi &&& mask.extractLsb' 26 6 ≠ value.extractLsb' 26 6) :
    (((hi ++ u) &&& mask) == value) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have e : ((hi ++ u) &&& mask) = value := beq_iff_eq.mp yes
  apply h
  have both := congrArg (fun w : BitVec 32 => w.extractLsb' 26 6) e
  simpa only [BitVec.extractLsb'_and, @BitVec.extractLsb'_append_eq_left 6 26] using both

private theorem badWord (hi : BitVec 6) (u : BitVec 26) (value : BitVec 32)
    (h : hi ≠ value.extractLsb' 26 6) : ((hi ++ u) == value) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  apply h
  have e : (hi ++ u) = value := beq_iff_eq.mp yes
  simpa only [@BitVec.extractLsb'_append_eq_left 6 26] using
    congrArg (fun w : BitVec 32 => w.extractLsb' 26 6) e

theorem branchDecode (link : Bool) (u : BitVec 26) :
    decode (branchWord link u) = some (if link then .bl (branchOffset u) else .b (branchOffset u)) := by
  have g251 : ((branchWord link u) == 0xd503201f#32) = false := by cases link <;> apply badWord <;> decide
  have g255 : (((branchWord link u) &&& 0xffe0001f#32) == 0xd4000001#32) = false := by cases link <;> apply badPrefix <;> decide
  have g257 : (((branchWord link u) &&& 0xffe0001f#32) == 0xd4200000#32) = false := by cases link <;> apply badPrefix <;> decide
  have g261 : (((branchWord link u) &&& 0xfffff01f#32) == 0xd503201f#32) = false := by cases link <;> apply badPrefix <;> decide
  have g267 : (((branchWord link u) &&& 0xffff0000#32) == 0x00000000#32 && (branchWord link u) != 0#32) = false := by
    have h : ((branchWord link u &&& 0xffff0000#32) == 0#32) = false := by
      cases link <;> apply badPrefix <;> decide
    simp [h]
  have g271 : (((branchWord link u) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by cases link <;> apply badPrefix <;> decide
  have g275 : (((branchWord link u) &&& 0x1f000000#32) == 0x10000000#32) = false := by cases link <;> apply badPrefix <;> decide
  have g287 : (((branchWord link u) &&& 0x1f800000#32) == 0x11000000#32) = false := by cases link <;> apply badPrefix <;> decide
  have g297 : (((branchWord link u) &&& 0x1f800000#32) == 0x12000000#32) = false := by cases link <;> apply badPrefix <;> decide
  have g315 : (((branchWord link u) &&& 0x1f800000#32) == 0x12800000#32) = false := by cases link <;> apply badPrefix <;> decide
  have g331 : (((branchWord link u) &&& 0x1f800000#32) == 0x13000000#32) = false := by cases link <;> apply badPrefix <;> decide
  have g350 : (((branchWord link u) &&& 0x7f800000#32) == 0x13800000#32) = false := by cases link <;> apply badPrefix <;> decide
  have g363 : (((branchWord link u) &&& 0x7c000000#32) == 0x14000000#32) = true := by
    change (((_ ++ u) &&& (0b011111#6 ++ 0#26)) == (0b000101#6 ++ 0#26)) = true
    rw [BitVec.and_append, BitVec.and_zero]
    cases link <;> decide
  have lo : (branchWord link u).extractLsb' 0 26 = u := by exact BitVec.extractLsb'_append_eq_right
  have hi : (branchWord link u).getLsbD 31 = link := by
    unfold branchWord
    rw [@BitVec.getLsbD_append 6 26 31]
    cases link <;> rfl
  simp only [decode,g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, lo, hi, Bool.false_eq_true, ↓reduceIte]
  cases link <;> rfl

theorem branchAllStates (link : Bool) (u : BitVec 26) {O V : Type} [VmMeta V] (s : CpuState O V) :
    (decode (branchWord link u)).map (fun i => execInstPure i s) =
      some ((if link then s.writeReg64 Reg.lr (s.pc + 4) else s).setPC (s.pc + branchOffset u)) := by
  rw [branchDecode]
  cases link <;> rfl

theorem branch_effects (link : Bool) (u : BitVec 26) (s t : State) :
    (decode (branchWord link u)).map (instEffects s t) = some [] := by
  rw [branchDecode]
  cases link <;> cases h : s.dit <;>
    simp [instEffects, instEffectsBase, isDitCovered, nonDitDataVals, h]

theorem step_of_fetch {O V : Type} [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V)
    (i : Instr) (run : s.status = .Running) (fetch : p.fetchMem s.mem s.pc = some i)
    (pure : i ≠ .system false 0#16) :
    Step p s t ↔ t = execInstPure i s := by
  constructor
  · intro h
    cases h with
    | exec _ h _ =>
      rw [fetch] at h
      cases Option.some.inj h
      rfl
    | exec_svc _ h _ =>
      rw [fetch] at h
      exact (pure (Option.some.inj h)).elim
    | halt_unmapped _ h => rw [fetch] at h; contradiction
  · rintro rfl
    exact .exec run fetch pure

theorem branchStep {O V : Type} [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V)
    (link : Bool) (u : BitVec 26) (run : s.status = .Running)
    (aligned : s.pc.toNat % 4 = 0) (permitted : s.mem.canExec s.pc 4 = true)
    (loaded : s.mem.read32 s.pc = branchWord link u) :
    Step p s t ↔ t = (if link then s.writeReg64 Reg.lr (s.pc + 4) else s).setPC
      (s.pc + branchOffset u) := by
  have fetch : p.fetchMem s.mem s.pc = some (if link then .bl (branchOffset u) else .b (branchOffset u)) := by
    simp [CpuProgram.fetchMem, aligned, permitted, loaded, branchDecode]
  rw [step_of_fetch p s t _ run fetch (by cases link <;> intro e <;> contradiction)]
  cases link <;> rfl

theorem branchTrace (p : Program) (s t : State) (link : Bool) (u : BitVec 26)
    (aligned : s.pc.toNat % 4 = 0) (permitted : s.mem.canExec s.pc 4 = true)
    (loaded : s.mem.read32 s.pc = branchWord link u) :
    stepEffects p s t = [.pc s.pc] := by
  have noEffects := branch_effects link u s t
  rw [branchDecode] at noEffects
  have noEff := Option.some.inj noEffects
  simp [stepEffects, CpuProgram.fetchMem, aligned, permitted, loaded, branchDecode, noEff]

theorem noFetchStep {O V : Type} [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V)
    (run : s.status = .Running)
    (bad : s.pc.toNat % 4 ≠ 0 ∨ s.mem.canExec s.pc 4 = false) :
    Step p s t ↔ t = {s with status := .Halted} := by
  have fetch : p.fetchMem s.mem s.pc = none := by
    rcases bad with h | h
    · simp [CpuProgram.fetchMem, h]
    · simp [CpuProgram.fetchMem, h]
  constructor
  · intro h
    cases h with
    | exec _ h _ => rw [fetch] at h; contradiction
    | exec_svc _ h _ => rw [fetch] at h; contradiction
    | halt_unmapped => rfl
  · rintro rfl
    exact .halt_unmapped run fetch

#print axioms branchStep
#print axioms branchTrace
#print axioms noFetchStep
#print axioms branchAllStates
#print axioms branch_effects
end HOLBridge.DeepMind
