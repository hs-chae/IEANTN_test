import LCMClosure.Issued

namespace LCMClosure
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
open Arm64 BinaryLCM

/-- A finite prefix of the same deterministic execution, stopped before any
    fetch of the designated return instruction. -/
inductive Prefix (f : Reference.State → Option Reference.State) :
    Reference.State → Reference.State → Prop where
  | refl (s) : Prefix f s s
  | next {s t u} (live : s.pc ≠ 0x410020#64) (step : f s = some t)
      (tail : Prefix f t u) : Prefix f s u

theorem prefix_from_path (f : Reference.State → Option Reference.State) (edge : Edge f)
    {a b : FreshA64.State} (path : FreshA64.Application.Path a b)
    (code : FreshA64.Application.CodeLoaded a.mem)
    (s : Cpu) (rel : FreshTransfer.project s = a) (g : FreshTransfer.Grants s.mem) :
    ∃ t : Cpu, Prefix f (Reference.project s) (Reference.project t) ∧
      FreshTransfer.project t = b ∧ FreshTransfer.Grants t.mem ∧
      FreshA64.Application.CodeLoaded (FreshTransfer.project t).mem := by
  induction path generalizing s with
  | refl a => exact ⟨s,.refl _,rel,g,rel ▸ code⟩
  | cons live _ checked _ ih =>
    subst_vars
    obtain ⟨i,h⟩ := FreshTransfer.checked_edge _ _ code (checked FreshTransfer.tight FreshTransfer.tight_OK)
    have store : i.val = 34 → ∃ k : Fin 512, (FreshTransfer.project s).regs 4 +
        ((FreshTransfer.project s).regs 0 <<< 3) = FreshTransfer.slot k := by
      intro hi
      obtain ⟨k,address⟩ := h.store hi
      exact ⟨k,address.trans (by simp only [FreshA64.Application.slot,FreshTransfer.slot,
        Nat.toUInt64,UInt64.ofNat_add]; rfl)⟩
    obtain ⟨one,exec,_,perm⟩ := projected_next f edge i s g h.pc h.image store
    obtain ⟨t,tail,last,grants,loaded⟩ := ih h.loaded _ (exec.trans h.exec) (g.transport perm)
    exact ⟨t,.next (fun e => live (congrArg UInt64.ofBitVec e)) one tail,last,grants,loaded⟩

namespace NativeStore
open HOLBridge.SiteMemory HOLBridge.StatePorts HOLBridge.DeepMind

/-- The exported native event and all eight little-endian bytes, including
    the frame at every other address, come from the same graph successor. -/
theorem footprint (s : Cpu) :
    (result (Reference.project s)).history = [.inl (access false (ea s))] ∧
    storeGraph (ea s) (s.readReg64 (.gpr 11)) s.mem.read8 (result (Reference.project s)).arch.bytes := by
  have native := result_native (Reference.project s)
  unfold entry at native
  rw [bytes_of_projection s] at native
  have h := (graph_iff false s ([] : History Unit) _).mp native
  rw [h]
  exact ⟨rfl,(write64_graph s.mem (ea s) (s.readReg64 (.gpr 11)) _).mpr rfl⟩

private theorem readback_of_graph (before after : Reference.State) (a v : BitVec 64)
    (bus : storeGraph a v before.mem.byte after.mem.byte) : after.mem.read64 a = v := by
  let m := Reference.realizeMemory after.mem
  have shape := HOLBridge.Logic.bus_iff busTypes (laneAddress a) (laneValue v)
  have inside := ((shape before.mem.byte after.mem.byte).mp bus).1
  have same : storeGraph a v m.read8 m.read8 :=
    (shape m.read8 m.read8).mpr ⟨inside,fun _ _ => rfl⟩
  have word := (read64_graph m a v).mp same
  have ref := Reference.load64_project m a
  rw [Reference.project_realizeMemory] at ref
  exact ref.trans word

/-- Each prime has a reached source STR with its own index and data operand,
    whose successor installs the entire memory of the original native graph. -/
theorem each_write (p : CpuProgram Unit Unit) (a : Reference.State) (valid : Reference.ValidEntry a)
    (i : Fin FreshA64.Application.expected.length) :
    ∃ before after : Reference.State, Prefix tick a before ∧ before.pc = 0x400088 ∧
      before.mem.fetch32 before.pc = raw false ∧ before.readX 4 = 0x420008 ∧
      before.readX 0 = BitVec.ofNat 64 i.val ∧
      before.readX 11 = BitVec.ofNat 64 FreshA64.Application.expected[i.val] ∧
      tick before = some after ∧ graph false (entry before) (result before) ∧
      after.mem.byte = (result before).arch.bytes ∧
      (result before).history = [.inl (access false (BinaryLCM.slot i.val))] ∧
      storeGraph (BinaryLCM.slot i.val) (BitVec.ofNat 64 FreshA64.Application.expected[i.val])
        before.mem.byte after.mem.byte ∧
      after.mem.read64 (BinaryLCM.slot i.val) = BitVec.ofNat 64 FreshA64.Application.expected[i.val] := by
  let d := Reference.realize a
  have hd : Reference.project d = a := Reference.project_realize _
  obtain ⟨init,grant⟩ := represents_entry d (Reference.valid_realize valid)
  obtain ⟨u,path,atSite⟩ := Issued.each _ init i
  obtain ⟨s,pref,project,grants,loaded⟩ := prefix_from_path tick (edge p) path init.2.1 d rfl grant
  rw [← project] at atSite
  obtain ⟨pc,index,base,value⟩ := atSite
  have location : s.pc = BinaryLCM.site 34 := congrArg UInt64.toBitVec pc
  have source : s.mem.read32 s.pc = loadedWord 34 := by
    rw [show s.pc = (FreshTransfer.site 34).toBitVec from location,FreshTransfer.fetch_bytes]
    exact congrArg UInt32.toBitVec ((loaded 34).trans (FreshTransfer.words_match 34))
  have image : (Reference.project s).mem.fetch32 (Reference.project s).pc = raw false :=
    (Reference.load32_project _ _).trans (source.trans (by decide +kernel))
  have x : s.mem.canExec s.pc 4 = true := by rw [show s.pc = (FreshTransfer.site 34).toBitVec from location]; exact grants.code 34
  have bound : i.val < 512 := i.isLt.trans_le (by rw [FreshA64.Application.expected_length]; decide)
  let j : Fin 512 := ⟨i,bound⟩
  have eqi : s.readReg64 (.gpr 0) = BitVec.ofNat 64 i.val := congrArg UInt64.toBitVec index
  have eqb : s.readReg64 (.gpr 4) = 0x420008 := congrArg UInt64.toBitVec base
  have address : s.readReg64 (.gpr 4) + (s.readReg64 (.gpr 0) <<< 3) = BinaryLCM.slot j := by
    rw [eqb,eqi]
    change 0x420008#64 + (BitVec.ofNat 64 i.val <<< 3) = 0x420008#64 + BitVec.ofNat 64 (8*i.val)
    rw [Nat.mul_comm,BitVec.ofNat_mul]
    congr 1
    generalize BitVec.ofNat 64 i.val = v
    bv_normalize
  have data : s.mem.canWrite (BinaryLCM.slot j) 8 = true := (slots j) ▸ grants.output j
  have one := edge p 34 s location source x (fun _ => ⟨j,address,data⟩)
  let after := Reference.project (execInstPure (FreshTransfer.dmInstr 34) s)
  have output : after.mem.byte = (result (Reference.project s)).arch.bytes := by
    unfold tick at one
    rw [ite_eq_left (show (Reference.project s).pc = BinaryLCM.site 34 from location),ite_eq_left image] at one
    cases step : AslClosure.tick (Reference.project s) with
    | none => simp [step] at one
    | some t => simpa [step,install,after] using congrArg (fun o => o.map fun r => r.mem.byte) one.symm
  have ea_eq : ea s = BinaryLCM.slot i.val := address
  have reg : s.readReg64 (.gpr 11) = BitVec.ofNat 64 FreshA64.Application.expected[i.val] :=
    congrArg UInt64.toBitVec value
  obtain ⟨event,bus⟩ := footprint s
  rw [ea_eq] at event bus
  rw [← output,reg] at bus
  exact ⟨Reference.project s,after,hd ▸ pref,location,image,eqb,eqi,reg,one,result_native (Reference.project s),output,event,bus,
    readback_of_graph (Reference.project s) after (BinaryLCM.slot i.val) _ bus⟩

end NativeStore
end LCMClosure
