import OriginalClosure.BranchLookahead

namespace RoundFive
open Arm64
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

def address (k : Nat) := BitVec.ofNat 64 (4*k)
def word (k : Nat) := BitVec.ofNat 32 (0xb4000020+k)
def inst (k : Nat) := Instr.cbz .W64 false (.gpr (BitVec.ofNat 5 k)) 4
def memory : Mem LinuxVmMeta := Mem.ofFn (fun a =>
  if a.toNat%4=0 then BitVec.ofNat 8 (32+a.toNat/4%32)
  else if a.toNat%4=3 then 0xb4 else 0) (fun _ => some Perm.rx)

def cpu (inputs : BitVec 31) (k : Nat) : State where
  os := {}
  pc := address k
  dit := true
  regs := ⟨fun r => if inputs.getLsbD r.toNat then 0 else 1⟩
  mem := memory

private theorem fields : ∀ k : Fin 31, memory.read32 (address k) = word k ∧
    decode (word k) = some (inst k) ∧ (address k).toNat%4=0 ∧
    address (k.val+1) = address k+4 := by decide +kernel

private theorem loaded (p : Program) (v : BitVec 31) (k : Fin 31) :
    p.fetchMem (cpu v k).mem (cpu v k).pc = some (inst k) := by
  obtain ⟨w,dec,aligned,_⟩ := fields k
  change p.fetchMem memory (address k) = _
  have rx : memory.canExec (address k) 4 = true := rfl
  simp [CpuProgram.fetchMem,aligned,rx,w,dec]

theorem one_iff (p : Program) (v : BitVec 31) (k : Fin 31) (t : State) :
    Step p (cpu v k) t ↔ t = cpu v (k.val+1) := by
  have next := (fields k).2.2.2
  rw [HOLBridge.DeepMind.step_of_fetch p _ _ _ rfl (loaded p v k) (by simp [inst])]
  unfold inst
  simp only [execInstPure,Bool.false_eq_true,↓reduceIte]
  split <;> simp only [CpuState.advancePC,CpuState.setPC,cpu,next] <;> rfl

theorem one (p : Program) (v : BitVec 31) (k : Fin 31) :
    Step p (cpu v k) (cpu v (k.val+1)) ∧
    stepEffects p (cpu v k) (cpu v (k.val+1)) = [.pc (address k)] := by
  exact ⟨(one_iff p v k _).mpr rfl,by simp only [stepEffects,loaded]; rfl⟩

def observations (start : Nat) : Nat → List Effect
  | 0 => []
  | n+1 => .pc (address start) :: observations (start+1) n

theorem partial_run (p : Program) (v : BitVec 31) {start len : Nat} (bound : start+len≤31) :
    StepsTrace p (cpu v start) (cpu v (start+len)) (observations start len) := by
  induction len generalizing start with
  | zero => exact .refl _
  | succ n ih =>
    let k : Fin 31 := ⟨start,by omega⟩
    obtain ⟨hop,obs⟩ := one p v k
    have rest := ih (start := start+1) (by omega)
    have both := StepsTrace.step hop rest
    rw [obs] at both
    simpa only [Nat.add_right_comm start 1 n,Nat.add_succ,observations,List.cons_append,List.nil_append] using both

theorem constant_time_inputs (p : Program) (v : BitVec 31) :
    StepsTrace p (cpu v 0) (cpu v 31) (observations 0 31) ∧
    ctTrace? (observations 0 31) = some (observations 0 31) := by
  refine ⟨partial_run p v (by decide : 0+31≤31),?_⟩
  rfl

/-- Even giving a decoder the immutable byte image and the final PC cannot
    recover the register predicates from the resulting full constant-time trace. -/
theorem no_decoder (p : Program) : ¬ ∃ f : (BitVec 64 → BitVec 8) → List Effect → BitVec 64 → BitVec 31,
    ∀ (v : BitVec 31) (log visible : List Effect),
      StepsTrace p (cpu v 0) (cpu v 31) log → ctTrace? log = some visible →
      f memory.read8 visible (cpu v 31).pc = v := by
  rintro ⟨f,h⟩
  have each (v : BitVec 31) : f memory.read8 (observations 0 31) (address 31) = v :=
    h v _ _ (constant_time_inputs p v).1 (constant_time_inputs p v).2
  exact (by decide : (0 : BitVec 31) ≠ 1) ((each 0).symm.trans (each 1))

#print axioms no_decoder
#print axioms constant_time_inputs
end RoundFive
