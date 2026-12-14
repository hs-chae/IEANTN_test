import MemoryFormulaTerms

namespace HOLBridge.Physical.MemSite
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.Ports
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000

abbrev MemoryState := NativeFields (SiteMemory.History EventPorts.MemOther)
def pack (s : MemoryState) : State := ⟨s.arch,s.history.map EventPorts.fromMem⟩
def unpack (s : State) : MemoryState := ⟨s.arch,s.history.map EventPorts.toMem⟩
theorem unpack_pack (s : MemoryState) : unpack (pack s)=s :=
  congrArg (NativeFields.mk s.arch) (EventPorts.history_isomorphisms.1 s.history)
theorem pack_unpack (s : State) : pack (unpack s)=s :=
  congrArg (NativeFields.mk s.arch) (EventPorts.history_isomorphisms.2.1 s.history)
theorem unpack_eq (s : State) (t : MemoryState) : unpack s=t ↔ s=pack t :=
  ⟨fun h => (pack_unpack s).symm.trans (congrArg pack h),fun h => h ▸ unpack_pack t⟩

def original (b : Bool) := if b then siteLdr else siteStr
def guard (b : Bool) := if b then siteLdrGuard else siteStrGuard
def outcome (b : Bool) := if b then siteLdrOutcome else siteStrOutcome
def sourceStep (b : Bool) (s t : State) := interpret (outcome b) (fun _ _ => False) s t

theorem guard_iff (b : Bool) (R : State → State → Prop) (s t : State) :
    interpret (guard b) R s t ↔ SiteMemory.image b s.arch := by cases b <;> rfl

private theorem wireByte (v : BitVec 64) (i : BitVec 3) :
    BitVec.ofNat 8 ((v.toNat / 2^(8*i.toNat)) % 2^8)=laneValue v i := by
  apply BitVec.eq_of_toNat_eq
  simp [laneValue,Nat.shiftRight_eq_div_pow]

private def wireData (lane : BitVec 64 → BitVec 3 → BitVec 8) (b : Bool) (s : State)
    (a v : BitVec 64) (m : BitVec 64 → BitVec 8) :=
  let block := bus.eval (Env.nil (φ := busTypes)) (laneAddress a) (lane v) s.arch.bytes
  if b then block s.arch.bytes ∧ m=s.arch.bytes else block m ∧ v=s.arch.regs 11

def event (b : Bool) (a : BitVec 64) : EventPorts.Payload :=
  EventPorts.fromMem (.inl (SiteMemory.access b a))
private def wireState (b : Bool) (s : State) (a p v : BitVec 64) (m : BitVec 64 → BitVec 8) : State :=
  ⟨⟨p,if b then SiteMemory.write11 s.arch.regs v else s.arch.regs,s.arch.vectors,s.arch.flags,m⟩,event b a::s.history⟩

private def wire (lane : BitVec 64 → BitVec 3 → BitVec 8) (b : Bool) (s t : State) :=
  ∃ a p v m, move.eval (Env.nil (φ := sourceMoveTypes))
    (addGraph (s.arch.regs 4) (s.arch.regs 0 <<< 3)) (addGraph s.arch.pc 4)
    (wireData lane b s) (wireState b s) t a p v m

private theorem exact_wires (b : Bool) (R : State → State → Prop) (s t : State) :
    interpret (outcome b) R s t ↔ (4 ∣ s.arch.pc.toNat) ∧ wire laneValue b s t := by
  let sourceLane := fun (v : BitVec 64) (i : BitVec 3) => BitVec.ofNat 8 ((v.toNat / 2^(8*i.toNat)) % 2^8)
  have same : sourceLane=laneValue := funext fun v => funext fun i => wireByte v i
  rw [← same]
  cases b <;> rfl

private theorem wireState_pack (b : Bool) (s : State) (a p v : BitVec 64) (m : BitVec 64 → BitVec 8) :
    wireState b s a p v m=pack (SiteMemory.assembled (unpack s) b a p v m) := by
  cases b <;> simp [wireState,pack,unpack,SiteMemory.assembled,event,List.map_map,Function.comp_def,EventPorts.mem_right]

private theorem graph_wires (b : Bool) (s t : State) :
    wire laneValue b s t ↔ SiteMemory.graph b (unpack s) (unpack t) := by
  unfold wire SiteMemory.graph
  refine exists_congr fun a => exists_congr fun p => exists_congr fun v => exists_congr fun m => ?_
  refine (Logic.move_iff sourceMoveTypes _ _ _ _ t a p v m).trans (Iff.trans ?_
    (Logic.move_iff (SiteMemory.portTypes EventPorts.MemOther) _ _ _ _ (unpack t) a p v m).symm)
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  refine and_congr ?_ ?_
  · cases b <;> rfl
  · exact (congrArg (t=·) (wireState_pack b s a p v m)).to_iff.trans (unpack_eq t _).symm

theorem outcome_iff (b : Bool) (R : State → State → Prop) (s t : State) :
    interpret (outcome b) R s t ↔ s.arch.pc.toNat%4=0 ∧ SiteMemory.graph b (unpack s) (unpack t) := by
  rw [exact_wires,graph_wires,Nat.dvd_iff_mod_eq_zero]

theorem exact_original (b : Bool) (R : State → State → Prop) : interpret (original b) R ↔
    ∀ s t, SiteMemory.image b s.arch → (R s t ↔ sourceStep b s t) := by
  have shape : interpret (original b) R ↔ ∀ s t, interpret (guard b) R s t → (R s t ↔ interpret (outcome b) R s t) := by
    cases b
    · exact siteStr_structure R
    · exact siteLdr_structure R
  refine shape.trans ⟨fun h s t bytes => ?_,fun h s t bytes => ?_⟩
  · exact (h s t ((guard_iff ..).mpr bytes)).trans ((outcome_iff ..).trans (outcome_iff ..).symm)
  · exact (h s t ((guard_iff ..).mp bytes)).trans ((outcome_iff ..).trans (outcome_iff ..).symm)

theorem deterministic [VmMeta Meta] (b : Bool) (y : CpuState O Meta) (h : History) (t : State) :
    sourceStep b ⟨dm y,h⟩ t ↔ y.pc.toNat%4=0 ∧ t=⟨dm (SiteMemory.success b y),event b (SiteMemory.ea y)::h⟩ := by
  unfold sourceStep
  rw [outcome_iff]
  change (_ ∧ SiteMemory.graph b ⟨dm y,h.map EventPorts.toMem⟩ (unpack t)) ↔ _
  rw [SiteMemory.graph_iff,unpack_eq]
  simp [pack,event,List.map_map,Function.comp_def,EventPorts.mem_right,dm]

def Bidirectional [VmMeta Meta] (b : Bool) (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) :=
  (∀ t, sourceStep b s t → ∃ u, Step p y u ∧ Related t u) ∧
  (∀ u, Step p y u → ∃ t, sourceStep b s t ∧ Related t u)

theorem comparison_iff [VmMeta Meta] (b : Bool) (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (image : SiteMemory.image b s.arch) : Bidirectional b p s y ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ SiteMemory.permitted b y=true
    else y.status≠.Running := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  let post : State := ⟨dm (SiteMemory.success b y),event b (SiteMemory.ea y)::h⟩
  have fetch := (SiteMemory.raw_image y b).mpr image
  by_cases align : y.pc.toNat%4=0
  · rw [ite_eq_left align]
    have nt (t : State) : sourceStep b ⟨dm y,h⟩ t ↔ t=post := (deterministic ..).trans (and_iff_right align)
    have advance : (SiteMemory.success b y).pc=y.pc+4 := by cases b <;> rfl
    have diff : y.pc+4#64 ≠ y.pc := by
      intro h
      exact (by decide : 4#64≠0#64) ((BitVec.add_right_inj y.pc).mp (h.trans (BitVec.add_zero y.pc).symm))
    constructor
    · intro bi
      obtain ⟨u,st,matchState⟩ := bi.1 post ((nt _).mpr rfl)
      obtain ⟨running,actual⟩ := (SiteMemory.step p y u b fetch).mp st
      have pc := congrArg Arch.pc matchState
      change (SiteMemory.success b y).pc=u.pc at pc
      rw [advance,actual] at pc
      refine ⟨running,?_⟩
      by_cases exec : y.mem.canExec y.pc 4=true
      · rw [ite_eq_left ⟨align,exec⟩] at pc
        refine ⟨exec,?_⟩
        by_cases data : SiteMemory.permitted b y=true
        · exact data
        · rw [ite_eq_right data] at pc
          exact False.elim (diff pc)
      · rw [ite_eq_right (fun ok => exec ok.2)] at pc
        exact False.elim (diff pc)
    · rintro ⟨running,exec,data⟩
      have dt (u : CpuState O Meta) : Step p y u ↔ u=SiteMemory.success b y := by
        simpa [running,align,exec,data] using SiteMemory.step p y u b fetch
      constructor
      · intro t step
        obtain rfl := (nt _).mp step
        exact ⟨_,(dt _).mpr rfl,rfl⟩
      · intro u step
        obtain rfl := (dt _).mp step
        exact ⟨post,(nt _).mpr rfl,rfl⟩
  · rw [ite_eq_right align]
    constructor
    · intro bi run
      obtain ⟨t,st,_⟩ := bi.2 _ ((noFetchStep p y _ run (.inl align)).mpr rfl)
      exact align ((deterministic ..).mp st).1
    · intro stopped
      exact ⟨fun _ st => False.elim (align ((deterministic ..).mp st).1),
        fun u st => False.elim (stopped (((SiteMemory.step p y u b fetch).mp st).1))⟩

theorem original_comparison_iff [VmMeta Meta] (b : Bool) (R : State → State → Prop)
    (proof : interpret (original b) R) (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (image : SiteMemory.image b s.arch) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ SiteMemory.permitted b y=true
    else y.status≠.Running := by
  have port (t : State) := (exact_original b R).mp proof s t image
  simp only [port]
  exact comparison_iff b p s y rel image

theorem observations (b : Bool) (p : Program) (y u : Arm64.State) (s : State) (h : History)
    (bytes : SiteMemory.image b (dm y)) (step : sourceStep b ⟨dm y,h⟩ s) :
    s.history=event b (SiteMemory.ea y)::h ∧ stepEffects p y u=.pc y.pc ::
      (if y.mem.canExec y.pc 4=true ∧ SiteMemory.permitted b y=true then
        SiteMemory.baseEvent b (SiteMemory.ea y)::(if y.dit then [] else
          [.nonDit [SiteMemory.packed (if b then y.mem else u.mem) (SiteMemory.ea y)]]) else []) := by
  obtain ⟨align,rfl⟩ := (deterministic ..).mp step
  exact ⟨rfl,by simpa [align] using SiteMemory.trace p y u b ((SiteMemory.raw_image y b).mpr bytes)⟩

#print axioms comparison_iff
#print axioms original_comparison_iff
#print axioms observations
#print axioms exact_original
#print axioms deterministic
end HOLBridge.Physical.MemSite
