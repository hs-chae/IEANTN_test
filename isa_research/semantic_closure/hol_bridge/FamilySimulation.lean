import FamilyAction

namespace HOLBridge.FamilyMemory
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.Ports
open HOLBridge.SiteMemory (History)

def updated (r : BitVec 5 → BitVec 64) (d : BitVec 5) (v : BitVec 64) :=
  if d=31#5 then r else fun i => if i=d then v else r i

def assembled (s : NativeFields (History H)) (load : Bool) (d : BitVec 5) (a p v : BitVec 64)
    (mem : BitVec 64 → BitVec 8) : NativeFields (History H) :=
  ⟨⟨p,(if load then updated s.arch.regs d v else s.arch.regs),s.arch.vectors,s.arch.flags,mem⟩,
    .inl (SiteMemory.access load a) :: s.history⟩

def transfer (b : Bool) (s : NativeFields (History H)) (d : BitVec 5) (a v : BitVec 64)
    (mem : BitVec 64 → BitVec 8) : Prop :=
  if b then storeGraph a v s.arch.bytes s.arch.bytes ∧ mem=s.arch.bytes
  else storeGraph a v s.arch.bytes mem ∧ v=zr s.arch d

def normal (b : Bool) (n m d : BitVec 5) (k : Bool) (s t : NativeFields (History H)) : Prop :=
  ∃ a p v z, move.eval (Env.nil (φ := SiteMemory.portTypes H))
    (addGraph (s.arch.regs n) (off s.arch m k)) (addGraph s.arch.pc 4)
    (transfer b s d) (assembled s b d) t a p v z

private theorem normalWires (b : Bool) (n m d : BitVec 5) (k : Bool) (s t : NativeFields (History H)) :
    normal b n m d k s t ↔ ∃ a p v z, addGraph (s.arch.regs n) (off s.arch m k) a ∧
      addGraph s.arch.pc 4 p ∧ transfer b s d a v z ∧ t=assembled s b d a p v z :=
  exists_congr fun a => exists_congr fun p => exists_congr fun v => exists_congr fun z =>
    Logic.move_iff (SiteMemory.portTypes H) (addGraph (s.arch.regs n) (off s.arch m k))
      (addGraph s.arch.pc 4) (transfer b s d) (assembled s b d) t a p v z

def nativeStep (b : Bool) (n m d : BitVec 5) (k : Bool) (s t : NativeFields (History H)) : Prop :=
  s.arch.pc.toNat%4=0 ∧ (ready s.arch n → normal b n m d k s t)

private theorem update_read (s : CpuState O V) (d : BitVec 5) (v : BitVec 64) :
    (dm (s.writeReg64 (Reg.fromZRBits d) v)).regs = updated (dm s).regs d v := by
  funext i
  by_cases zero : d=31#5
  · subst d
    rfl
  · by_cases sp : i=31#5
    · subst i
      simp [Reg.fromZRBits,CpuState.writeReg64,updated,dm,zero,Ne.symm zero]
    · by_cases hit : i=d <;> simp [Reg.fromZRBits,CpuState.writeReg64,updated,dm,RegFile.read,RegFile.write,zero,sp,hit]

private theorem assembled_load [VmMeta V] (s : CpuState O V) (h : History H)
    (d : BitVec 5) (a : BitVec 64) :
    assembled ⟨dm s,h⟩ true d a (s.pc+4) (s.mem.read64 a) s.mem.read8 =
      ⟨dm (doneState true s a d),.inl (SiteMemory.access true a)::h⟩ := by
  exact congrArg (fun r => (⟨⟨s.pc+4,r,(dm s).vectors,(dm s).flags,s.mem.read8⟩,
    .inl (SiteMemory.access true a)::h⟩ : NativeFields (History H))) (update_read s d (s.mem.read64 a)).symm

private theorem assembled_store [VmMeta V] (s : CpuState O V) (h : History H)
    (d : BitVec 5) (a : BitVec 64) :
    assembled ⟨dm s,h⟩ false d a (s.pc+4) (s.readReg64 (Reg.fromZRBits d))
      (s.mem.write64 a (s.readReg64 (Reg.fromZRBits d))).read8 =
      ⟨dm (doneState false s a d),.inl (SiteMemory.access false a)::h⟩ := rfl

theorem normal_iff [VmMeta V] (s : CpuState O V) (h : History H) (b : Bool)
    (n m d : BitVec 5) (k : Bool) (t : NativeFields (History H)) :
    normal b n m d k ⟨dm s,h⟩ t ↔
      t=⟨dm (doneState b s (address (dm s) n m k) d),.inl (SiteMemory.access b (address (dm s) n m k))::h⟩ := by
  let a := address (dm s) n m k
  have addr : (dm s).regs n + off (dm s) m k = a := rfl
  cases b
  · simp only [normalWires,addGraph_iff,addr,transfer,Bool.false_eq_true,↓reduceIte,← zr_read]
    constructor
    · rintro ⟨a',p,v,mem,rfl,rfl,⟨bus,rfl⟩,rfl⟩
      rw [(write64_graph s.mem a (s.readReg64 (Reg.fromZRBits d)) mem).mp bus]
      exact assembled_store s h d a
    · rintro rfl
      exact ⟨_,_,_,_,rfl,rfl,⟨(write64_graph ..).mpr rfl,rfl⟩,(assembled_store s h d a).symm⟩
  · simp only [normalWires,addGraph_iff,addr,transfer,↓reduceIte]
    constructor
    · rintro ⟨a',p,v,mem,rfl,rfl,⟨bus,rfl⟩,rfl⟩
      rw [← (read64_graph s.mem a v).mp bus]
      exact assembled_load s h d a
    · rintro rfl
      exact ⟨_,_,_,_,rfl,rfl,⟨(read64_graph ..).mpr rfl,rfl⟩,(assembled_load s h d a).symm⟩

theorem outcomes [VmMeta V] (p : CpuProgram O V) (s : NativeFields (History H)) (y : CpuState O V)
    (b : Bool) (n m d : BitVec 5) (k : BitVec 1) (rel : Related s y)
    (bytes : bytesAt s.arch (word b n m d k)) (running : y.status=.Running)
    (align : y.pc.toNat%4=0) (exec : y.mem.canExec y.pc 4=true) (ok : ready s.arch n)
    (access : allowed b y (address s.arch n m (k.getLsbD 0))=true) :
    (∀ t, nativeStep b n m d (k.getLsbD 0) s t → ∃ u, Step p y u ∧ Related t u) ∧
    (∀ u, Step p y u → ∃ t, nativeStep b n m d (k.getLsbD 0) s t ∧ Related t u) := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  have raw := (fetched_bytes y _).mpr bytes
  have sp := (ready_iff y n).mp ok
  have guard : (dm y).pc.toNat%4=0 := align
  have acc : allowed b y (address (dm y) n m (k.getLsbD 0))=true := access
  have nt (t : NativeFields (History H)) :
      nativeStep b n m d (k.getLsbD 0) ⟨dm y,h⟩ t ↔ t=
        ⟨dm (doneState b y (address (dm y) n m (k.getLsbD 0)) d),
          .inl (SiteMemory.access b (address (dm y) n m (k.getLsbD 0)))::h⟩ := by
    exact (and_iff_right guard).trans ((imp_iff_right ok).trans (normal_iff ..))
  have dt (u : CpuState O V) : Step p y u ↔ u=doneState b y (address (dm y) n m (k.getLsbD 0)) d := by
    have step := fullStep p y u b n m d k raw
    rw [ite_eq_left ⟨align,exec⟩,ite_eq_left sp,ite_eq_left acc] at step
    exact step.trans (and_iff_right running)
  constructor
  · intro t nat
    rw [nt] at nat
    exact ⟨_,(dt _).mpr rfl,nat ▸ rfl⟩
  · intro u st
    rw [dt] at st
    exact ⟨_,(nt _).mpr rfl,st ▸ rfl⟩

theorem matched_entries (a : Arch) (seed : CpuState O Unit) (h : History H) (b : Bool)
    (n m t : BitVec 5) (k : BitVec 1) (bytes : bytesAt a (word b n m t k))
    (align : a.pc.toNat%4=0) (run : seed.status=.Running) :
    (∃ d : CpuState O Unit, Related (⟨a,h⟩ : NativeFields (History H)) d ∧
      d.status=.Running ∧ d.pc.toNat%4=0 ∧ d.mem.read32 d.pc=word b n m t k ∧
      d.mem.canExec d.pc 4=true ∧ checkRegSPAligned d (Reg.fromSPBits n)=true ∧
      allowed b d (address a n m (k.getLsbD 0))=true) ↔
      ready a n ∧ (b=false → SiteMemory.separate a.pc (address a n m (k.getLsbD 0))) := by
  constructor
  · rintro ⟨d,rel,_,_,_,x,sp,w⟩
    change a=dm d at rel
    subst a
    refine ⟨(ready_iff ..).mpr sp,?_⟩
    rintro rfl
    exact SiteMemory.writable_disjoint d.mem d.pc _ x w
  · rintro ⟨sp,need⟩
    have avail : ∃ d : CpuState O Unit, dm d=a ∧ d.status=seed.status ∧ d.mem.canExec a.pc 4=true ∧
        allowed b d (address a n m (k.getLsbD 0))=true := by
      cases b
      · exact (SiteMemory.store_permission_coverage a seed _).mpr (need rfl)
      · exact SiteMemory.load_permission_coverage a seed _
    obtain ⟨d,form,stat,x,data⟩ := avail
    subst a
    exact ⟨d,rfl,stat.trans run,align,(fetched_bytes ..).mpr bytes,x,(ready_iff ..).mp sp,data⟩

theorem events (p : Program) (y u : State) (h : History H) (t : NativeFields (History H))
    (b : Bool) (n m d : BitVec 5) (k : BitVec 1) (bytes : bytesAt (dm y) (word b n m d k))
    (exec : y.mem.canExec y.pc 4=true) (ok : ready (dm y) n)
    (data : allowed b y (address (dm y) n m (k.getLsbD 0))=true)
    (native : nativeStep b n m d (k.getLsbD 0) ⟨dm y,h⟩ t) :
    let a := address (dm y) n m (k.getLsbD 0)
    t.history = .inl (SiteMemory.access b a)::h ∧
    stepEffects p y u = .pc y.pc :: SiteMemory.baseEvent b a ::
      (if y.dit then [] else [.nonDit [SiteMemory.packed (if b then y.mem else u.mem) a]]) ∧
    (stepEffects p y u).filterMap observe = [SiteMemory.access b a] := by
  have frame := (normal_iff ..).mp (native.2 ok)
  have trace := fullTrace p y u b n m d k ((fetched_bytes ..).mpr bytes)
  rw [ite_eq_left ⟨native.1,exec,(ready_iff ..).mp ok,data⟩] at trace
  refine ⟨frame ▸ rfl,trace,?_⟩
  rw [trace]
  cases b <;> cases y.dit <;> rfl

theorem native_total [VmMeta V] (b : Bool) (n m d : BitVec 5) (k : Bool)
    (y : CpuState O V) (h : History H) (t : NativeFields (History H)) :
    nativeStep b n m d k ⟨dm y,h⟩ t ↔ y.pc.toNat%4=0 ∧ (ready (dm y) n →
      t=⟨dm (doneState b y (address (dm y) n m k) d),.inl (SiteMemory.access b (address (dm y) n m k))::h⟩) := by
  unfold nativeStep
  rw [normal_iff]
  rfl

private theorem changedPC (x : BitVec 64) : x + 4#64 ≠ x := by
  intro eq
  have undo := congrArg (fun v => v-x) eq
  change (x + 4#64) - x = x - x at undo
  rw [BitVec.add_comm x,BitVec.add_sub_cancel,BitVec.sub_self] at undo
  exact (by decide : 4#64 ≠ 0#64) undo

private theorem done_pc [VmMeta V] (b : Bool) (s : CpuState O V) (a : BitVec 64) (d : BitVec 5) :
    (doneState b s a d).pc = s.pc + 4#64 := by cases b <;> rfl

/-- On an aligned entry, every failure of the shared success domain has a native successor
    whose architecture is unavailable in the original Lean Step relation. -/
theorem excluded_mismatch [VmMeta V] (p : CpuProgram O V) (y : CpuState O V) (h : History H)
    (b : Bool) (n m d : BitVec 5) (k : BitVec 1) (bytes : bytesAt (dm y) (word b n m d k))
    (align : y.pc.toNat%4=0) (bad : ¬(y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧
      ready (dm y) n ∧ allowed b y (address (dm y) n m (k.getLsbD 0))=true)) :
    ∃ t, nativeStep b n m d (k.getLsbD 0) ⟨dm y,h⟩ t ∧ ∀ u, Step p y u → ¬Related t u := by
  let a := address (dm y) n m (k.getLsbD 0)
  refine ⟨_,(native_total b n m d (k.getLsbD 0) y h _).mpr ⟨align,fun _ => rfl⟩,?_⟩
  intro u st rel
  have ⟨run,out⟩ := (fullStep p y u b n m d k ((fetched_bytes ..).mpr bytes)).mp st
  have pc := congrArg Arch.pc rel
  change (doneState b y a d).pc = u.pc at pc
  rw [done_pc] at pc
  apply changedPC y.pc
  refine pc.trans ?_
  rw [out]
  by_cases fetch : y.pc.toNat%4=0 ∧ y.mem.canExec y.pc 4=true
  · rw [ite_eq_left fetch]
    by_cases sp : checkRegSPAligned y (Reg.fromSPBits n)=true
    · have deny : ¬allowed b y (address (dm y) n m (k.getLsbD 0))=true :=
        fun ok => bad ⟨run,fetch.2,(ready_iff ..).mpr sp,ok⟩
      rw [ite_eq_left sp,ite_eq_right deny]
      rfl
    · rw [ite_eq_right sp]
      rfl
  · rw [ite_eq_right fetch]

theorem rejectedSP [VmMeta V] (p : CpuProgram O V) (y : CpuState O V) (h : History H)
    (b : Bool) (n m d : BitVec 5) (k : BitVec 1) (bytes : bytesAt (dm y) (word b n m d k))
    (run : y.status=.Running) (align : y.pc.toNat%4=0) (exec : y.mem.canExec y.pc 4=true)
    (bad : ¬ready (dm y) n) :
    (∀ t, nativeStep b n m d (k.getLsbD 0) ⟨dm y,h⟩ t) ∧
    (∀ u, Step p y u ↔ u=y.setStatus (.Exception "SP alignment fault")) := by
  refine ⟨fun _ => ⟨align,fun ok => False.elim (bad ok)⟩,fun u => ?_⟩
  have step := fullStep p y u b n m d k ((fetched_bytes ..).mpr bytes)
  rw [ite_eq_left ⟨align,exec⟩,ite_eq_right (fun v => bad ((ready_iff ..).mpr v))] at step
  exact step.trans (and_iff_right run)

#print axioms normal_iff
#print axioms outcomes
#print axioms matched_entries
#print axioms events
#print axioms excluded_mismatch
#print axioms rejectedSP
end HOLBridge.FamilyMemory
