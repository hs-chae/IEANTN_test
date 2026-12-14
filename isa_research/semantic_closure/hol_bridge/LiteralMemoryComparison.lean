import LiteralMemoryTerms
import LiteralMemoryDecode
import PrefetchComparison

namespace HOLBridge.Physical.LiteralRow
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.LiteralMemory
open HOLBridge.FamilyMemory (bytesAt fetched_bytes)
open RegMemory (fetchWord fetchWord_iff)
set_option maxHeartbeats 4000000

theorem guard_iff (r : BitVec 32) (R : State → State → Prop) (s t : State) :
    interpret literalMemGuard R r s t ↔ domain r ∧ bytesAt s.arch r := by
  change (_ ∧ MulFamily.byteGuard s.arch r) ↔ _
  rw [MulFamily.byteGuard_iff]
  rfl

theorem exact_original (R : State → State → Prop) : interpret literalMem R ↔
    ∀ r s t, domain r ∧ bytesAt s.arch r → ¬R s t := by
  rw [literalMem_structure]
  constructor
  · intro h r s t img
    exact (h r s t ((guard_iff ..).mpr img)).mp
  · intro h r s t img
    exact ⟨h r s t ((guard_iff ..).mp img),False.elim⟩

theorem source_checked : interpret literalMem MemOutside.noSource :=
  (exact_original _).mpr (fun _ _ _ _ f => f)

def length : Kind → Nat
  | .w32 | .ldrsw | .s32 => 4
  | .x64 | .d64 => 8
  | .q128 => 16
  | .prefetch | .reserved => 0

def loaded (action : Kind) (d : BitVec 5) (a : BitVec 64) (s : CpuState O Meta) : CpuState O Meta :=
  match action with
  | .w32 => (s.writeReg32 (Reg.fromZRBits d) (s.mem.read32 a)).advancePC
  | .x64 => (s.writeReg64 (Reg.fromZRBits d) (s.mem.read64 a)).advancePC
  | .ldrsw => (s.writeReg64 (Reg.fromZRBits d) ((s.mem.read32 a).signExtend 64)).advancePC
  | .s32 => (s.writeVReg128 d ((s.mem.read32 a).zeroExtend 128)).advancePC
  | .d64 => (s.writeVReg128 d ((s.mem.read64 a).zeroExtend 128)).advancePC
  | .q128 => (s.writeVReg128 d (s.mem.read128 a)).advancePC
  | .prefetch => s.advancePC
  | .reserved => {s with status:=.Halted}

def result [VmMeta Meta] (action : Kind) (i : BitVec 19) (d : BitVec 5) (s : CpuState O Meta) :=
  let a := s.pc + offset i
  match action with
  | .prefetch => s.advancePC
  | .reserved => {s with status:=.Halted}
  | other => if s.mem.canRead a (length other) then loaded other d a s else s.setStatus (.Exception "permission fault")

private theorem rejected [VmMeta Meta] (p : CpuProgram O Meta) (s t : CpuState O Meta)
    (run : s.status=.Running) (fetch : p.fetchMem s.mem s.pc=none) : Step p s t ↔ t={s with status:=.Halted} := by
  constructor
  · intro st
    cases st with
    | exec _ h _ => simp [fetch] at h
    | exec_svc _ h _ => simp [fetch] at h
    | halt_unmapped => rfl
  · rintro rfl
    exact .halt_unmapped run fetch

private theorem action_step [VmMeta Meta] (p : CpuProgram O Meta) (s t : CpuState O Meta) (c : Kind)
    (i : BitVec 19) (d : BitVec 5) (run : s.status=.Running) (fetch : p.fetchMem s.mem s.pc=op c i d) :
    Step p s t ↔ t=result c i d s := by
  cases c
  case reserved => exact rejected p s t run fetch
  case prefetch => exact step_of_fetch p s t _ run (show p.fetchMem s.mem s.pc=some (.prfmLit d _) from fetch) (by simp)
  all_goals simp only [op] at fetch
  all_goals rw [step_of_fetch p s t _ run fetch (by simp)]
  all_goals rcases Bool.eq_false_or_eq_true (s.mem.canRead (s.pc+offset i) 4) with four|four <;>
    rcases Bool.eq_false_or_eq_true (s.mem.canRead (s.pc+offset i) 8) with eight|eight <;>
    rcases Bool.eq_false_or_eq_true (s.mem.canRead (s.pc+offset i) 16) with sixteen|sixteen
  all_goals simp [result,length,loaded,execInstPure,execLdrLit,Mem.readSized,Mem.readSimdSized,
    CpuState.writeReg,CpuState.writeReg32,MemWidth.bytes,SimdMemSize.bytes] at four eight sixteen ⊢ <;> simp [four,eight,sixteen]

theorem fullStep [VmMeta Meta] (p : CpuProgram O Meta) (s t : CpuState O Meta) (v : Bool)
    (k : BitVec 2) (i : BitVec 19) (d : BitVec 5) (img : bytesAt (dm s) (word v k i d)) :
    Step p s t ↔ s.status=.Running ∧ t=(if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
      then result (kind v k) i d s else {s with status:=.Halted}) := by
  by_cases run : s.status=.Running
  · rw [and_iff_right run]
    by_cases ok : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left ok]
      apply action_step _ _ _ _ _ _ run
      simp [CpuProgram.fetchMem,ok.1,ok.2,(fetched_bytes ..).mpr img,decode_word]
    · rw [ite_eq_right ok]
      apply noFetchStep p s t run
      by_cases align : s.pc.toNat%4=0
      · exact Or.inr (Bool.eq_false_iff.mpr fun ex => ok ⟨align,ex⟩)
      · exact Or.inl align
  · simp only [run,false_and,iff_false]
    intro st
    cases st <;> contradiction

def dataRead (s : Arm64.State) (a : BitVec 64) (n : Nat) : List Effect :=
  match packBytesLE (s.mem.readBytes a n) with
  | [] => [.memRead a n]
  | words => [.memRead a n,.nonDit words]

def traceTail (c : Kind) (i : BitVec 19) (s : Arm64.State) : List Effect :=
  let a := s.pc + offset i
  match c with
  | .reserved => []
  | .prefetch => [.memRead a 0]
  | other => if s.mem.canRead a (length other) then dataRead s a (length other) else []

theorem fullTrace (p : Program) (s u : Arm64.State) (v : Bool) (k : BitVec 2) (i : BitVec 19) (d : BitVec 5)
    (img : bytesAt (dm s) (word v k i d)) :
    stepEffects p s u=.pc s.pc :: (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then traceTail (kind v k) i s else []) := by
  have raw := (fetched_bytes ..).mpr img
  unfold stepEffects
  by_cases ok : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
  · have fetched : p.fetchMem s.mem s.pc=op (kind v k) i d := by
      simp [CpuProgram.fetchMem,ok.1,ok.2,raw,decode_word]
    rw [fetched,ite_eq_left ok]
    generalize kind v k = c
    cases c
    case prefetch | reserved => cases dit : s.dit <;> simp [op,instEffects,instEffectsBase,traceTail,nonDitDataVals,isDitCovered,dit]
    all_goals rcases Bool.eq_false_or_eq_true (s.mem.canRead (s.pc+offset i) 4) with four|four <;>
      rcases Bool.eq_false_or_eq_true (s.mem.canRead (s.pc+offset i) 8) with eight|eight <;>
      rcases Bool.eq_false_or_eq_true (s.mem.canRead (s.pc+offset i) 16) with sixteen|sixteen
    all_goals cases dit : s.dit <;> simp [op,instEffects,instEffectsBase,isDitCovered,nonDitDataVals,memDataWords,
      traceTail,dataRead,length,MemWidth.bytes,SimdMemSize.bytes,dit] at four eight sixteen ⊢ <;> simp [four,eight,sixteen]
    all_goals first
      | rfl
      | (cases packBytesLE (s.mem.readBytes (s.pc + offset i) 4) <;> rfl)
      | (cases packBytesLE (s.mem.readBytes (s.pc + offset i) 8) <;> rfl)
      | (cases packBytesLE (s.mem.readBytes (s.pc + offset i) 16) <;> rfl)
  · rw [ite_eq_right ok]
    by_cases align : s.pc.toNat%4=0
    · have ex : s.mem.canExec s.pc 4=false := Bool.eq_false_iff.mpr fun granted => ok ⟨align,granted⟩
      simp [CpuProgram.fetchMem,align,ex]
    · simp [CpuProgram.fetchMem,align]

theorem comparison [VmMeta Meta] (R : State → State → Prop) (root : interpret literalMem R) (p : CpuProgram O Meta)
    (s : State) (y : CpuState O Meta) (rel : Related s y) (area : domain (fetchWord s.arch)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
    y.status≠.Running := by
  let w := fetchWord s.arch
  have img := (fetchWord_iff ..).mp ((complete w).mp area)
  have step (u : CpuState O Meta) := fullStep p y u _ _ _ _ (rel ▸ img)
  have stuck (t : State) := (exact_original R).mp root w s t ⟨area,(fetchWord_iff ..).mp rfl⟩
  constructor
  · intro bi run
    obtain ⟨t,nt,_⟩ := bi.2 _ ((step _).mpr ⟨run,rfl⟩)
    exact stuck t nt
  · intro stop
    exact ⟨fun t ht => False.elim (stuck t ht),fun u hu => False.elim (stop ((step u).mp hu).1)⟩

theorem fetched_comparison [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (area : domain (fetchWord s.arch)) :
    ((∀ t, MemOutside.noSource s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, MemOutside.noSource s t ∧ Related t u)) ↔ y.status≠.Running :=
  comparison _ source_checked p s y rel area

#print axioms fullStep
#print axioms fullTrace
#print axioms fetched_comparison
end HOLBridge.Physical.LiteralRow
