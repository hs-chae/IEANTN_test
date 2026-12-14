import LCMClosure.UnsignedDivision
import LCMClosure.StoredCover

namespace LCMClosure.UnsignedDivision
open Arm64 BinaryLCM BinaryLCM.ASL HOLBridge
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

def select (w : BitVec 32) := (w &&& 0xffe0fc00#32 == 0x9ac00800#32)
def fromWord (w : BitVec 32) := (w.extractLsb' 5 5,w.extractLsb' 16 5,w.extractLsb' 0 5)

/-- The successful instruction fetch supplies the only word dispatched here. -/
noncomputable def executeFetched (a : Reference.State) (w : BitVec 32) : Option Reference.State :=
  if select w then
    let (n,m,d) := fromWord w
    source n m d a
  else NativeStore.tick a

/-- Frozen pre-repair entry. Its simple fetch lacks the selected 48-bit
    identity-translation check. Kept as a regression witness. -/
noncomputable def legacyTick (a : Reference.State) : Option Reference.State :=
  a.fetch.bind (executeFetched a)

/-- The production division application uses the released source memory fetch,
    including the configured four-byte physical-range and permission checks. -/
noncomputable def tick (a : Reference.State) : Option Reference.State :=
  (AslClosure.memoryFetch a).bind (executeFetched a)

private theorem wordSites (i : Fin 41) :
    select (loadedWord i)=true → let (n,m,d) := fromWord (loadedWord i)
    loadedWord i=word n m d ∧
    Arm64.decode (loadedWord i)=some (FreshTransfer.dmInstr i) ∧
    FreshTransfer.dmInstr i ≠ .system false 0 := by
  revert i; decide +kernel

private theorem fetched (i : Fin 41) (s : Cpu) (pc : s.pc=site i)
    (raw : s.mem.read32 s.pc=loadedWord i) (grant : s.mem.canExec s.pc 4=true) :
    AslClosure.memoryFetch (Reference.project s) = some (loadedWord i) := by
  have loc : (Reference.project s).pc = site i := pc
  have permission := (Reference.accessible_fetch_project s.mem s.pc 4).trans grant
  have ⟨aligned,inRange⟩ := Platform.sitePlatform i
  rw [AslClosure.memoryFetch_original,Platform.fetch_eq _
    (loc ▸ aligned) (loc ▸ inRange) permission]
  exact congrArg some ((Reference.load32_project s.mem s.pc).trans raw)

theorem edge (p : CpuProgram Unit Unit) : Edge tick := by
  intro i s pc bytes grant store
  have image := fetched i s pc bytes grant
  unfold tick
  rw [image]
  simp only [Option.bind_some,executeFetched]
  by_cases choose : select (loadedWord i)=true
  · obtain ⟨raw,decoded,plain⟩ := wordSites i choose
    let f := fromWord (loadedWord i)
    let live : Cpu := {s with status := .Running}
    have align : live.pc.toNat%4=0 := pc ▸ (show ∀ j : Fin 41, (site j).toNat%4=0 by decide +kernel) i
    obtain ⟨u,all,src⟩ := real_step p live f.1 f.2.1 f.2.2 (bytes.trans raw) align grant rfl
    have grantLive : live.mem.canExec live.pc 4=true := grant
    have rawLive : live.mem.read32 live.pc=loadedWord i := bytes
    have found : p.fetchMem live.mem live.pc = some (FreshTransfer.dmInstr i) := by
      simp [CpuProgram.fetchMem,align,grantLive,rawLive,decoded]
    have actual := (all _).mp (Step.exec rfl found plain)
    rw [←actual] at src
    have same : Reference.project (execInstPure (FreshTransfer.dmInstr i) live) =
        Reference.project (execInstPure (FreshTransfer.dmInstr i) s) := by
      have act : FreshTransfer.dmInstr i = Division.division (word f.1 f.2.1 f.2.2) false := by
        obtain ⟨dom,op,_⟩ := original_fields f.1 f.2.1 f.2.2
        have atw : Arm64.decode (word f.1 f.2.1 f.2.2)=some (FreshTransfer.dmInstr i) :=
          (congrArg Arm64.decode raw).symm.trans decoded
        rw [Division.decode_outside _ dom,op] at atw
        exact (Option.some.inj atw).symm
      rw [act,Division.execution,Division.execution]
      obtain ⟨_,_,width,rn,rm,rd⟩ := original_fields f.1 f.2.1 f.2.2
      simp only [Division.result,width,CpuState.writeReg,Reference.project_advance,write_zr,rd]
      rfl
    rw [same] at src
    change (if select (loadedWord i)=true then source f.1 f.2.1 f.2.2 (Reference.project s) else _) = _
    rw [ite_eq_left choose]
    exact src
  · simpa [choose] using NativeStore.edge p i s pc bytes grant store

theorem buffer (p : CpuProgram Unit Unit) (a : Reference.State) (valid : Reference.ValidEntry a) :
    Buffer tick a := buffer_from_flow tick (follow_edges tick (edge p)) a valid

theorem quantitative (p : CpuProgram Unit Unit) (hd : Dusart2018.v1.proposition_5_4) (n : ℕ)
    (hn : 10712529 ≤ n) : ISAConsumer.HistoricalBound n :=
  quantitative_from_result tick (certify_buffer tick _ (buffer p _ LanguageReference.initialEntry)) hd n hn

end LCMClosure.UnsignedDivision
