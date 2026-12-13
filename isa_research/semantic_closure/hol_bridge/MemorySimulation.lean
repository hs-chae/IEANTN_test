import MemoryPermissions

namespace HOLBridge.SiteMemory
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.Ports

abbrev History (H : Type) := List (Sum Access H)

def write11 (r : BitVec 5 → BitVec 64) (v : BitVec 64) (i : BitVec 5) : BitVec 64 :=
  if i = 11#5 then v else r i

def assembled (s : NativeFields (History H)) (load : Bool) (a pc v : BitVec 64)
    (bytes : BitVec 64 → BitVec 8) : NativeFields (History H) :=
  ⟨⟨pc,(if load then write11 s.arch.regs v else s.arch.regs),s.arch.vectors,s.arch.flags,bytes⟩,
   .inl (access load a) :: s.history⟩

def portTypes (H : Type) : String → Type
  | "A" => BitVec 64
  | "B" => BitVec 64 → BitVec 8
  | _ => NativeFields (History H)

private def dataBus (load : Bool) (s : NativeFields (History H)) (a v : BitVec 64)
    (bytes : BitVec 64 → BitVec 8) : Prop :=
  if load then storeGraph a v s.arch.bytes s.arch.bytes ∧ bytes=s.arch.bytes
  else storeGraph a v s.arch.bytes bytes ∧ v=s.arch.regs 11

/-- Exactly the native six-field characterization. The register value, effective
    address, next PC and successor byte map all pass through checked ports. -/
def graph (load : Bool) (s t : NativeFields (History H)) : Prop :=
  ∃ a pc v bytes, move.eval (Env.nil (φ := portTypes H)) (addGraph (s.arch.regs 4) (s.arch.regs 0 <<< 3))
    (addGraph s.arch.pc 4) (dataBus load s) (assembled s load) t a pc v bytes

private theorem graph_wires (load : Bool) (s t : NativeFields (History H)) :
    graph load s t ↔ ∃ a pc v bytes,
    addGraph (s.arch.regs 4) (s.arch.regs 0 <<< 3) a ∧ addGraph s.arch.pc 4 pc ∧
    dataBus load s a v bytes ∧ t=assembled s load a pc v bytes :=
  exists_congr fun a => exists_congr fun pc => exists_congr fun v => exists_congr fun bytes =>
  Logic.move_iff (portTypes H) (addGraph (s.arch.regs 4) (s.arch.regs 0 <<< 3))
    (addGraph s.arch.pc 4) (dataBus load s) (assembled s load) t a pc v bytes

private theorem load_registers (s : CpuState O V) (v : BitVec 64) :
    (dm (s.writeReg64 (.gpr 11) v)).regs = write11 (dm s).regs v := by
  funext i
  by_cases sp : i=31#5
  · subst i
    rfl
  · by_cases rt : i=11#5
    · subst i
      rfl
    · simp [dm,write11,CpuState.writeReg64,RegFile.read,RegFile.write,sp,rt]

private theorem true_assembled [VmMeta V] (d : CpuState O V) (h : History H) :
    assembled ⟨dm d,h⟩ true (ea d) (d.pc+4) (d.mem.read64 (ea d)) d.mem.read8 =
    ⟨dm (success true d),.inl (access true (ea d)) :: h⟩ := by
  exact congrArg (fun regs => (⟨⟨d.pc+4,regs,(dm d).vectors,(dm d).flags,d.mem.read8⟩,
    .inl (access true (ea d)) :: h⟩ : NativeFields (History H)))
    (load_registers d (d.mem.read64 (ea d))).symm

private theorem false_assembled [VmMeta V] (d : CpuState O V) (h : History H) :
    assembled ⟨dm d,h⟩ false (ea d) (d.pc+4) (d.readReg64 (.gpr 11))
      (d.mem.write64 (ea d) (d.readReg64 (.gpr 11))).read8 =
    ⟨dm (success false d),.inl (access false (ea d)) :: h⟩ := rfl

theorem graph_iff [VmMeta V] (b : Bool) (d : CpuState O V) (h : History H) (t : NativeFields (History H)) :
    graph b ⟨dm d,h⟩ t ↔
      t=⟨dm (success b d),.inl (access b (ea d)) :: h⟩ := by
  have addr : (dm d).regs 4 + ((dm d).regs 0 <<< 3) = ea d := rfl
  have reg : (dm d).regs 11 = d.readReg64 (.gpr 11) := rfl
  cases b
  · simp only [graph_wires,dataBus,addGraph_iff,addr,reg,Bool.false_eq_true,↓reduceIte]
    constructor
    · rintro ⟨a,pc,v,bs,rfl,rfl,⟨bus,rfl⟩,rfl⟩
      have out := (write64_graph d.mem (ea d) (d.readReg64 (.gpr 11)) bs).mp bus
      rw [out]
      exact false_assembled d h
    · rintro rfl
      exact ⟨_,_,_,_,rfl,rfl,⟨(write64_graph ..).mpr rfl,rfl⟩,(false_assembled d h).symm⟩
  · simp only [graph_wires,dataBus,addGraph_iff,addr,↓reduceIte]
    constructor
    · rintro ⟨a,pc,v,bs,rfl,rfl,⟨bus,rfl⟩,rfl⟩
      have word := (read64_graph d.mem (ea d) v).mp bus
      rw [← word]
      exact true_assembled d h
    · rintro rfl
      exact ⟨_,_,_,_,rfl,rfl,⟨(read64_graph ..).mpr rfl,rfl⟩,(true_assembled d h).symm⟩

theorem outcomes [VmMeta V] (p : CpuProgram O V) (s : NativeFields (History H)) (d : CpuState O V)
    (b : Bool) (rel : Related s d) (matched : d.mem.read32 d.pc = raw b) (run : d.status=.Running)
    (align : d.pc.toNat%4=0) (exec : d.mem.canExec d.pc 4=true) (data : permitted b d=true) :
    (∀ t, graph b s t → ∃ u, Step p d u ∧ Related t u) ∧
    (∀ u, Step p d u → ∃ t, graph b s t ∧ Related t u) := by
  obtain ⟨a,h⟩ := s
  change a = dm d at rel
  subst a
  have dm_step (u : CpuState O V) : Step p d u ↔ u=success b d := by
    simpa [run,align,exec,data] using step p d u b matched
  constructor
  · intro t g
    rw [graph_iff] at g
    exact ⟨success b d,(dm_step _).mpr rfl,g ▸ rfl⟩
  · intro u st
    rw [dm_step] at st
    exact ⟨_,(graph_iff b d h _).mpr rfl,st ▸ rfl⟩

theorem raw_outcomes [VmMeta V] (p : CpuProgram O V) (s : NativeFields (History H)) (d : CpuState O V)
    (b : Bool) (rel : Related s d) (bytes : image b s.arch) (run : d.status=.Running)
    (align : d.pc.toNat%4=0) (exec : d.mem.canExec d.pc 4=true) (data : permitted b d=true) :
    (∀ t, graph b s t → ∃ u, Step p d u ∧ Related t u) ∧
    (∀ u, Step p d u → ∃ t, graph b s t ∧ Related t u) :=
  outcomes p s d b rel ((raw_image d b).mpr (rel ▸ bytes)) run align exec data

theorem event_correspondence (p : Program) (d u : State) (h : History H) (t : NativeFields (History H))
    (b : Bool) (bytes : image b (dm d)) (align : d.pc.toNat%4=0) (exec : d.mem.canExec d.pc 4=true)
    (data : permitted b d=true) (native : graph b ⟨dm d,h⟩ t) :
    t.history = .inl (access b (ea d)) :: h ∧
    stepEffects p d u = .pc d.pc :: baseEvent b (ea d) ::
      (if d.dit then [] else [.nonDit [packed (if b then d.mem else u.mem) (ea d)]]) ∧
    (stepEffects p d u).filterMap observe = [access b (ea d)] := by
  rw [graph_iff] at native
  have exactTrace := trace p d u b ((raw_image d b).mpr bytes)
  rw [ite_eq_left ⟨align,exec,data⟩] at exactTrace
  refine ⟨native ▸ rfl,exactTrace,?_⟩
  rw [exactTrace]
  cases b <;> cases d.dit <;> rfl

private theorem changedPC (x : BitVec 64) : x + 4#64 ≠ x := by
  intro eq
  have undo := congrArg (fun v => v-x) eq
  change (x + 4#64) - x = x - x at undo
  rw [BitVec.add_comm x,BitVec.add_sub_cancel,BitVec.sub_self] at undo
  exact (by decide : 4#64 ≠ 0#64) undo

theorem denied_divergence [VmMeta V] (p : CpuProgram O V) (d : CpuState O V) (h : History H) (b : Bool)
    (bytes : image b (dm d)) (run : d.status=.Running) (align : d.pc.toNat%4=0)
    (exec : d.mem.canExec d.pc 4=true) (denied : permitted b d=false) :
    (∃ t, graph b ⟨dm d,h⟩ t) ∧ (∃ u, Step p d u) ∧
    ∀ t u, graph b ⟨dm d,h⟩ t → Step p d u → ¬ Related t u := by
  have ds (u : CpuState O V) : Step p d u ↔ u = d.setStatus (.Exception "permission fault") := by
    simpa [run,align,exec,denied] using step p d u b ((raw_image d b).mpr bytes)
  refine ⟨⟨_,(graph_iff b d h _).mpr rfl⟩,⟨_,(ds _).mpr rfl⟩,?_⟩
  intro t u g step rel
  rw [graph_iff] at g
  rw [ds] at step
  subst t
  subst u
  have pc := congrArg Arch.pc rel
  cases b <;> exact changedPC d.pc pc

def archAddress (a : Arch) := a.regs 4 + (a.regs 0 <<< 3)

theorem matched_entries (a : Arch) (seed : CpuState O Unit) (h : History H) (b : Bool)
    (bytes : image b a) (align : a.pc.toNat%4=0) (run : seed.status=.Running) :
    (∃ d : CpuState O Unit, Related (⟨a,h⟩ : NativeFields (History H)) d ∧
      d.status=.Running ∧ d.pc.toNat%4=0 ∧ d.mem.read32 d.pc=raw b ∧
      d.mem.canExec d.pc 4=true ∧ permitted b d=true) ↔
      (b=false → separate a.pc (archAddress a)) := by
  constructor
  · rintro ⟨d,rel,_,_,_,x,w⟩ rfl
    change a = dm d at rel
    subst a
    exact writable_disjoint d.mem d.pc (ea d) x w
  · intro need
    have ready : ∃ d : CpuState O Unit, dm d=a ∧ d.status=seed.status ∧ d.mem.canExec a.pc 4=true ∧
      (if b then d.mem.canRead (archAddress a) 8 else d.mem.canWrite (archAddress a) 8)=true := by
      cases b
      · exact (store_permission_coverage a seed (archAddress a)).mpr (need rfl)
      · exact load_permission_coverage a seed (archAddress a)
    obtain ⟨d,form,stat,x,data⟩ := ready
    subst a
    exact ⟨d,rfl,stat.trans run,align,(raw_image d b).mpr bytes,x,data⟩

theorem fetch_denied_divergence [VmMeta V] (p : CpuProgram O V) (d : CpuState O V)
    (h : History H) (b : Bool) (bytes : image b (dm d)) (run : d.status=.Running)
    (align : d.pc.toNat%4=0) (denied : d.mem.canExec d.pc 4=false) :
    (∃ t, graph b ⟨dm d,h⟩ t) ∧ (∃ u, Step p d u) ∧
    ∀ t u, graph b ⟨dm d,h⟩ t → Step p d u → ¬ Related t u := by
  have ds (u : CpuState O V) : Step p d u ↔ u = {d with status:=.Halted} := by
    simpa [run,align,denied] using step p d u b ((raw_image d b).mpr bytes)
  refine ⟨⟨_,(graph_iff b d h _).mpr rfl⟩,⟨_,(ds _).mpr rfl⟩,?_⟩
  intro t u g st rel
  rw [graph_iff] at g
  rw [ds] at st
  subst t
  subst u
  have pc := congrArg Arch.pc rel
  cases b <;> exact changedPC d.pc pc

#print axioms matched_entries
#print axioms fetch_denied_divergence
#print axioms raw_outcomes
#print axioms event_correspondence
#print axioms denied_divergence
#print axioms graph_iff
#print axioms outcomes
end HOLBridge.SiteMemory
