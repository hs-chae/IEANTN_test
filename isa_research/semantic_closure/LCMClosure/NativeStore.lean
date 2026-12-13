import LCMClosure.Reference
import MemorySimulation

namespace LCMClosure.NativeStore
open Arm64 BinaryLCM HOLBridge.StatePorts HOLBridge.SiteMemory
set_option maxHeartbeats 1000000

abbrev Fields := NativeFields (History Unit)

def entry (a : Reference.State) : Fields := ⟨dm (Reference.realize a),[]⟩

/-- This is a choice from the actual original-bound, typed HOL store graph.
    Its single possible result includes the complete post-memory function. -/
noncomputable def result (a : Reference.State) : Fields :=
  Classical.choose (show ∃ t, graph false (entry a) t from
    ⟨_,(graph_iff false (Reference.realize a) ([] : History Unit) _).mpr rfl⟩)

theorem result_native (a : Reference.State) : graph false (entry a) (result a) :=
  Classical.choose_spec _

/-- The original store supplies every output byte and the successor PC. The
    independent ASL step supplies protection, status and all side fields. -/
def install (t : Reference.State) (v : Fields) : Reference.State :=
  {t with pc := v.arch.pc, mem := {t.mem with byte := v.arch.bytes}}

noncomputable def tick (a : Reference.State) : Option Reference.State :=
  if a.pc = BinaryLCM.site 34 then
    if a.mem.fetch32 a.pc = raw false then
      (AslClosure.tick a).map (fun t => install t (result a))
    else none
  else AslClosure.tick a

theorem bytes_of_projection (s : Cpu) : dm (Reference.realize (Reference.project s)) = dm s := rfl

/-- Reconstruct the full native outcome from the physical instruction bytes,
    original permissions, and both native and DeepMind successor relations. -/
theorem returned_arch (p : CpuProgram Unit Unit) (s : Cpu)
    (image : s.mem.read32 s.pc = raw false) (align : s.pc.toNat % 4 = 0)
    (exec : s.mem.canExec s.pc 4 = true) (data : permitted false s = true) :
    (result (Reference.project s)).arch = dm (success false s) := by
  let d : Cpu := {s with status := .Running}
  have rel₀ : Related (entry (Reference.project s)) d := bytes_of_projection s
  have input : HOLBridge.SiteMemory.image false (entry (Reference.project s)).arch := by
    rw [show (entry (Reference.project s)).arch = dm d from rel₀]
    exact (raw_image d false).mp image
  have okpc : d.pc.toNat % 4 = 0 ∧ d.mem.canExec d.pc 4 = true := ⟨align,exec⟩
  have w : permitted false d = true := data
  obtain ⟨u,hu,rel⟩ :=
    (raw_outcomes p _ d false rel₀ input rfl okpc.1 okpc.2 w).1 _ (result_native _)
  have st := (step p d u false image).mp hu
  have successor : u = success false d := by
    rw [ite_eq_left okpc,ite_eq_left w] at st
    exact st.2
  rw [successor] at rel
  exact rel

theorem edge (p : CpuProgram Unit Unit) (i : Fin 41) (s : Cpu) (pc : s.pc = BinaryLCM.site i)
    (bytes : s.mem.read32 s.pc = BinaryLCM.loadedWord i) (fetch : s.mem.canExec s.pc 4 = true)
    (store : i.val = 34 → ∃ k : Fin 512,
      s.readReg64 (.gpr 4) + (s.readReg64 (.gpr 0) <<< 3) = BinaryLCM.slot k ∧
      s.mem.canWrite (BinaryLCM.slot k) 8 = true) :
    tick (Reference.project s) = some (Reference.project (execInstPure (FreshTransfer.dmInstr i) s)) := by
  have src := reference_edge i s pc bytes fetch store
  by_cases eq : i = 34
  · subst i
    have guard : (Reference.project s).pc = BinaryLCM.site 34 := pc
    have rawWord : s.mem.read32 s.pc = raw false := bytes.trans (by decide +kernel)
    have loaded : (Reference.project s).mem.fetch32 (Reference.project s).pc = raw false :=
      (Reference.load32_project _ _).trans rawWord
    obtain ⟨j,address,grant⟩ := store rfl
    have perm : permitted false s = true := by
      change s.mem.canWrite (s.readReg64 (.gpr 4) + (s.readReg64 (.gpr 0) <<< 3)) 8 = true
      rw [address]; exact grant
    have arch := returned_arch p s rawWord (by rw [pc]; decide) fetch perm
    have di : FreshTransfer.dmInstr ((34 : Fin 41).val) = action false := by decide +kernel
    rw [di,run_action,ite_eq_left perm] at src ⊢
    unfold tick
    rw [ite_eq_left guard,ite_eq_left loaded,src,Option.map_some]
    unfold install
    rw [arch]
    rfl
  · have distinct : BinaryLCM.site i ≠ BinaryLCM.site 34 := by
      have h : ∀ j : Fin 41, BinaryLCM.site j = BinaryLCM.site 34 → j = 34 := by decide +kernel
      exact fun e => eq (h i e)
    have other : (Reference.project s).pc ≠ BinaryLCM.site 34 := fun e => distinct (pc.symm.trans e)
    simpa [tick,other] using src

end LCMClosure.NativeStore
