import StatePorts
import Ripple

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace HOLBridge.StatePorts
open Arm64 HOLBridge.DeepMind HOLBridge.Ports

def dataWord (link : Bool) : BitVec 32 := if link then 0xd503245f else 0xd503201f

/-- The complete byte guard for the two common HINT controls; PC arithmetic wraps. -/
def fetchBytes (link : Bool) (a : Arch) : Prop :=
  a.pc.toNat % 4 = 0 ∧
  a.bytes a.pc = (if link then 0x5f else 0x1f) ∧
  a.bytes (a.pc+1) = (if link then 0x24 else 0x20) ∧
  a.bytes (a.pc+2) = 3 ∧ a.bytes (a.pc+3) = 0xd5

private theorem cat_iff {a c : BitVec m} {b d : BitVec n} :
    (a ++ b) = (c ++ d) ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using
                congrArg (fun w : BitVec (m+n) => w.extractLsb' n m) h,
           by simpa only [BitVec.extractLsb'_append_eq_right] using
                congrArg (fun w : BitVec (m+n) => w.extractLsb' 0 n) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem laneBytes (m : Mem V) (p : BitVec 64) (link : Bool) :
    m.read32 p = dataWord link ↔
    m.read8 p = (if link then 0x5f else 0x1f) ∧
    m.read8 (p+1) = (if link then 0x24 else 0x20) ∧
    m.read8 (p+2) = 3 ∧ m.read8 (p+3) = 0xd5 := by
  let lo : BitVec 8 := if link then 0x5f else 0x1f
  let mid : BitVec 8 := if link then 0x24 else 0x20
  have code : dataWord link = 0xd5#8 ++ 3#8 ++ mid ++ lo := by dsimp only [mid,lo]; cases link <;> decide +kernel
  rw [code]
  change (m.read8 (p+3#64) ++ m.read8 (p+2#64) ++ m.read8 (p+1#64) ++ m.read8 (p+0#64) =
    0xd5#8 ++ 3#8 ++ mid ++ lo) ↔ _
  simp only [BitVec.add_zero,cat_iff]
  exact ⟨fun ⟨⟨⟨d,c⟩,b⟩,a⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨⟨⟨d,c⟩,b⟩,a⟩⟩

def originalFrameTypes (S : Type) : String → Type
  | "A" => BitVec 64
  | _ => S

/-- The certified source relation on a complete PC-normalized state frame. -/
def frameGraph (S : Type) (p q : BitVec 64) (f g : S) : Prop :=
  frame.eval (Env.nil (φ := originalFrameTypes S)) p q f g

theorem frameGraph_iff (S : Type) (p q : BitVec 64) (f g : S) :
    frameGraph S p q f g ↔ p=q ∧ f=g := Logic.frame_iff (originalFrameTypes S) p q f g

def normalized (s : NativeFields E) : NativeFields E :=
  {s with arch := {s.arch with pc := 0}}

def nativeGraph (s t : NativeFields E) : Prop :=
  finish.eval (Env.nil (φ := originalFrameTypes (NativeFields E))) (addGraph s.arch.pc 4)
    t.arch.pc (normalized t) (normalized s)

theorem nativeGraph_iff (s t : NativeFields E) : nativeGraph s t ↔ t = nativeAdvance s := by
  refine (Logic.finish_iff (originalFrameTypes (NativeFields E)) (addGraph s.arch.pc 4)
    t.arch.pc (normalized t) (normalized s)).trans ?_
  change (∃ q, addGraph s.arch.pc 4 q ∧ frameGraph _ t.arch.pc q (normalized t) (normalized s)) ↔ _
  simp only [addGraph_iff,frameGraph_iff]
  constructor
  · rintro ⟨q,rfl,p,f⟩
    cases s with | mk a e =>
      cases t with | mk b d =>
        cases a; cases b
        simp_all [normalized,nativeAdvance]
  · rintro rfl
    exact ⟨_,rfl,rfl,rfl⟩

theorem positive_fetch {O V : Type} (p : CpuProgram O V) (s : CpuState O V) (b : Bool)
    (bytes : fetchBytes b (dm s)) (perm : s.mem.canExec s.pc 4 = true) :
    p.fetchMem s.mem s.pc = some (if b then .hint 34#7 else .nop) := by
  have h := (laneBytes s.mem s.pc b).mpr bytes.2
  have aligned : s.pc.toNat % 4 = 0 := bytes.1
  cases b
  · simp [CpuProgram.fetchMem, aligned, perm, h, dataWord, nop_decode]
  · simp [CpuProgram.fetchMem, aligned, perm, h, dataWord, bti_decode]

theorem dmHintStep {O V : Type} [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V) (b : Bool)
    (bytes : fetchBytes b (dm s)) (perm : s.mem.canExec s.pc 4 = true) (run : s.status = .Running) :
    Step p s t ↔ t = s.advancePC := by
  have h := positive_fetch p s b bytes perm
  rw [step_of_fetch p s t _ run h (by cases b <;> simp)]
  cases b <;> rfl

theorem dmHintTrace (p : Program) (s t : State) (b : Bool)
    (bytes : fetchBytes b (dm s)) (perm : s.mem.canExec s.pc 4 = true) :
    stepEffects p s t = [.pc s.pc] := by
  rw [stepEffects,positive_fetch p s b bytes perm]
  cases b <;> simp [hint_effects s t]

/-- Both quantifier directions for every related state and original successful
    fetch. The native graph uses the two shared HOL certificate terms. -/
theorem positive_outcomes {O V : Type} [VmMeta V] (p : CpuProgram O V) (s : NativeFields E)
    (d : CpuState O V) (b : Bool) (rel : Related s d) (bytes : fetchBytes b s.arch)
    (perm : d.mem.canExec d.pc 4 = true) (run : d.status = .Running) :
    (∀ t, nativeGraph s t → ∃ u, Step p d u ∧ Related t u) ∧
    (∀ u, Step p d u → ∃ t, nativeGraph s t ∧ Related t u) := by
  have steps := fun u => dmHintStep p d u b (rel ▸ bytes) perm run
  constructor
  · intro t h
    rw [nativeGraph_iff] at h
    exact ⟨d.advancePC,(steps _).mpr rfl,h ▸ advance_related s d rel⟩
  · intro u h
    rw [steps] at h
    exact ⟨nativeAdvance s,(nativeGraph_iff ..).mpr rfl,h ▸ advance_related s d rel⟩

theorem positive_events (p : Program) (s t : NativeFields E) (d u : State) (b : Bool)
    (rel : Related s d) (bytes : fetchBytes b s.arch) (perm : d.mem.canExec d.pc 4 = true)
    (native : nativeGraph s t) :
    t.history=s.history ∧ stepEffects p d u = [.pc d.pc] := by
  rw [nativeGraph_iff] at native
  exact ⟨native ▸ rfl,dmHintTrace p d u b (rel ▸ bytes) perm⟩

/-- Each admitted shared byte image has a running executable DM representative,
    and every original DM state already has a native architectural image. -/
theorem executable_coverage [VmMeta V] (a : Arch) (e : E) (seed : CpuState O V) (vm : V)
    (run : seed.status = .Running) (b : Bool) (bytes : fetchBytes b a) :
    ∃ d : CpuState O V, Related (⟨a,e⟩ : NativeFields E) d ∧ fetchBytes b (dm d) ∧
      d.status = .Running ∧ d.mem.canExec d.pc 4 = true := by
  let attrs (_ : BitVec 64) : Option (Perm × V) := some (Perm.rx,vm)
  let d := realize a seed attrs
  have form := (dm_onto a seed attrs).1
  exact ⟨d, form.symm, form ▸ bytes, run, rfl⟩

theorem dmHintTotal {O V : Type} [VmMeta V] (p : CpuProgram O V) (s u : CpuState O V) (b : Bool)
    (word : s.mem.read32 s.pc = dataWord b) :
    Step p s u ↔ s.status = .Running ∧
      u = if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then s.advancePC else {s with status:=.Halted} := by
  by_cases run : s.status = .Running
  · simp only [run,true_and]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      exact dmHintStep p s u b ⟨good.1,(laneBytes s.mem s.pc b).mp word⟩ good.2 run
    · rw [ite_eq_right good]
      apply noFetchStep p s u run
      by_cases aligned : s.pc.toNat % 4 = 0
      · exact Or.inr (Bool.eq_false_iff.mpr (fun perm => good ⟨aligned,perm⟩))
      · exact Or.inl aligned
  · simp only [run,false_and,iff_false]
    intro h
    cases h <;> contradiction

theorem bit_coordinate (w : BitVec n) (i : Nat) :
    w.getLsbD i = true ↔ (w.toNat / 2^i) % 2 = 1 := by
  change w.toNat.testBit i = true ↔ _
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

#print axioms dmHintTotal
#print axioms bit_coordinate
#print axioms executable_coverage
#print axioms laneBytes
#print axioms positive_outcomes
#print axioms positive_events
end HOLBridge.StatePorts
