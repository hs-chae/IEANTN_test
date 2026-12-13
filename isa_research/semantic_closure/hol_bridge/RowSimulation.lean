import RowAction
import FamilySimulation

namespace HOLBridge.RegisterOffset
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.Ports
open HOLBridge.FamilyMemory (rowWord ready ready_iff zr bytesAt fetched_bytes updated)
open HOLBridge.SiteMemory (History)

def assemble32 (s : NativeFields (History H)) (b : Bool) (d : BitVec 5) (a p v : BitVec 64)
    (mem : BitVec 64 → BitVec 8) : NativeFields (History H) :=
  ⟨⟨p,(if b then updated s.arch.regs d v else s.arch.regs),s.arch.vectors,s.arch.flags,mem⟩,
    .inl (access false b a)::s.history⟩

def transfer32 (b : Bool) (s : NativeFields (History H)) (d : BitVec 5) (a v : BitVec 64)
    (mem : BitVec 64 → BitVec 8) : Prop :=
  if b then Word32Bus.storeGraph a (v.truncate 32) s.arch.bytes s.arch.bytes ∧ mem=s.arch.bytes
  else Word32Bus.storeGraph a (v.truncate 32) s.arch.bytes mem ∧ v.truncate 32=(zr s.arch d).truncate 32

/-- The W32 native certificate passes the zero extension of the four-byte
    witness into exactly the same typed transfer term used for X64. -/
def normal32 (b : Bool) (n m d : BitVec 5) (k : Bool) (s t : NativeFields (History H)) : Prop :=
  ∃ a p, ∃ w : BitVec 32, ∃ z, move.eval (Env.nil (φ := SiteMemory.portTypes H))
    (addGraph (s.arch.regs n) (offset false k s.arch m)) (addGraph s.arch.pc 4)
    (transfer32 b s d) (assemble32 s b d) t a p (w.zeroExtend 64) z

private theorem wires32 (b : Bool) (n m d : BitVec 5) (k : Bool) (s t : NativeFields (History H)) :
    normal32 b n m d k s t ↔ ∃ a p, ∃ w : BitVec 32, ∃ z, addGraph (s.arch.regs n) (offset false k s.arch m) a ∧
      addGraph s.arch.pc 4 p ∧ transfer32 b s d a (w.zeroExtend 64) z ∧ t=assemble32 s b d a p (w.zeroExtend 64) z :=
  exists_congr fun a => exists_congr fun p => exists_congr fun w => exists_congr fun z =>
    Logic.move_iff (SiteMemory.portTypes H) (addGraph (s.arch.regs n) (offset false k s.arch m))
      (addGraph s.arch.pc 4) (transfer32 b s d) (assemble32 s b d) t a p (w.zeroExtend 64) z

private theorem load32 [VmMeta V] (s : CpuState O V) (h : History H)
    (d : BitVec 5) (a : BitVec 64) :
    assemble32 ⟨dm s,h⟩ true d a (s.pc+4) ((s.mem.read32 a).zeroExtend 64) s.mem.read8 =
      ⟨dm (doneState false true s a d),.inl (access false true a)::h⟩ :=
  congrArg (fun r => (⟨⟨s.pc+4,r,(dm s).vectors,(dm s).flags,s.mem.read8⟩,
    .inl (access false true a)::h⟩ : NativeFields (History H)))
    (FamilyMemory.update_read s d ((s.mem.read32 a).zeroExtend 64)).symm

private theorem store32 [VmMeta V] (s : CpuState O V) (h : History H)
    (d : BitVec 5) (a : BitVec 64) :
    assemble32 ⟨dm s,h⟩ false d a (s.pc+4) ((s.readReg32 (Reg.fromZRBits d)).zeroExtend 64)
      (s.mem.write32 a (s.readReg32 (Reg.fromZRBits d))).read8 =
      ⟨dm (doneState false false s a d),.inl (access false false a)::h⟩ := rfl

def normal (wide b : Bool) (n m d : BitVec 5) (k : Bool) (s t : NativeFields (History H)) : Prop :=
  if wide then FamilyMemory.normal b n m d k s t else normal32 b n m d k s t

theorem normal_iff [VmMeta V] (s : CpuState O V) (h : History H) (wide b : Bool)
    (n m d : BitVec 5) (k : Bool) (t : NativeFields (History H)) :
    normal wide b n m d k ⟨dm s,h⟩ t ↔
      t=⟨dm (doneState wide b s (address wide k (dm s) n m) d),.inl (access wide b (address wide k (dm s) n m))::h⟩ := by
  cases wide
  case true => exact FamilyMemory.normal_iff s h b n m d k t
  case false =>
    let a := address false k (dm s) n m
    have addr : (dm s).regs n + offset false k (dm s) m = a := rfl
    have narrow (w : BitVec 32) : (w.zeroExtend 64).truncate 32=w := by bv_normalize
    have read : (zr (dm s) d).truncate 32=s.readReg32 (Reg.fromZRBits d) :=
      congrArg (·.truncate 32) (FamilyMemory.zr_read s d).symm
    cases b
    · simp only [normal,Bool.false_eq_true,↓reduceIte,wires32,addGraph_iff,addr,transfer32,narrow,read]
      constructor
      · rintro ⟨a',p,v,mem,rfl,rfl,⟨bus,rfl⟩,rfl⟩
        rw [(Word32Bus.write32_graph ..).mp bus]
        exact store32 s h d a
      · rintro rfl
        exact ⟨_,_,_,_,rfl,rfl,⟨(Word32Bus.write32_graph ..).mpr rfl,rfl⟩,(store32 s h d a).symm⟩
    · simp only [normal,Bool.false_eq_true,↓reduceIte,wires32,addGraph_iff,addr,transfer32,narrow]
      constructor
      · rintro ⟨a',p,v,mem,rfl,rfl,⟨bus,rfl⟩,rfl⟩
        rw [← (Word32Bus.read32_graph ..).mp bus]
        exact load32 s h d a
      · rintro rfl
        exact ⟨_,_,_,_,rfl,rfl,⟨(Word32Bus.read32_graph ..).mpr rfl,rfl⟩,(load32 s h d a).symm⟩

def nativeStep (wide b : Bool) (n m d : BitVec 5) (k : Bool) (s t : NativeFields (History H)) : Prop :=
  s.arch.pc.toNat%4=0 ∧ (ready s.arch n → normal wide b n m d k s t)

theorem outcomes [VmMeta V] (p : CpuProgram O V) (s : NativeFields (History H)) (y : CpuState O V)
    (wide b : Bool) (n m d : BitVec 5) (k : BitVec 1) (rel : Related s y)
    (bytes : bytesAt s.arch (rowWord wide b n m d k)) (running : y.status=.Running)
    (align : y.pc.toNat%4=0) (exec : y.mem.canExec y.pc 4=true) (ok : ready s.arch n)
    (access : allowed wide b y (address wide (k.getLsbD 0) s.arch n m)=true) :
    (∀ t, nativeStep wide b n m d (k.getLsbD 0) s t → ∃ u, Step p y u ∧ Related t u) ∧
    (∀ u, Step p y u → ∃ t, nativeStep wide b n m d (k.getLsbD 0) s t ∧ Related t u) := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  have raw := (fetched_bytes y _).mpr bytes
  have sp := (ready_iff y n).mp ok
  have guard : (dm y).pc.toNat%4=0 := align
  have acc : allowed wide b y (address wide (k.getLsbD 0) (dm y) n m)=true := access
  have nt (t : NativeFields (History H)) :
      nativeStep wide b n m d (k.getLsbD 0) ⟨dm y,h⟩ t ↔ t=
        ⟨dm (doneState wide b y (address wide (k.getLsbD 0) (dm y) n m) d),
          .inl (RegisterOffset.access wide b (address wide (k.getLsbD 0) (dm y) n m))::h⟩ := by
    exact (and_iff_right guard).trans ((imp_iff_right ok).trans (normal_iff ..))
  have dt (u : CpuState O V) : Step p y u ↔ u=doneState wide b y (address wide (k.getLsbD 0) (dm y) n m) d := by
    have step := fullStep p y u wide b n m d k raw
    rw [ite_eq_left ⟨align,exec⟩,ite_eq_left sp,ite_eq_left acc] at step
    exact step.trans (and_iff_right running)
  constructor
  · intro t nat
    rw [nt] at nat
    exact ⟨_,(dt _).mpr rfl,nat ▸ rfl⟩
  · intro u st
    rw [dt] at st
    exact ⟨_,(nt _).mpr rfl,st ▸ rfl⟩

theorem matched_entries (a : Arch) (seed : CpuState O Unit) (h : History H) (wide b : Bool)
    (n m t : BitVec 5) (k : BitVec 1) (bytes : bytesAt a (rowWord wide b n m t k))
    (align : a.pc.toNat%4=0) (run : seed.status=.Running) :
    (∃ d : CpuState O Unit, Related (⟨a,h⟩ : NativeFields (History H)) d ∧
      d.status=.Running ∧ d.pc.toNat%4=0 ∧ d.mem.read32 d.pc=rowWord wide b n m t k ∧
      d.mem.canExec d.pc 4=true ∧ checkRegSPAligned d (Reg.fromSPBits n)=true ∧
      allowed wide b d (address wide (k.getLsbD 0) a n m)=true) ↔
      ready a n ∧ (b=false → SiteMemory.separateFor (width wide) a.pc (address wide (k.getLsbD 0) a n m)) := by
  constructor
  · rintro ⟨d,rel,_,_,_,x,sp,w⟩
    change a=dm d at rel
    subst a
    refine ⟨(ready_iff ..).mpr sp,?_⟩
    rintro rfl
    exact SiteMemory.writable_disjoint_for (width wide) d.mem d.pc _ x w
  · rintro ⟨sp,need⟩
    have avail : ∃ d : CpuState O Unit, dm d=a ∧ d.status=seed.status ∧ d.mem.canExec a.pc 4=true ∧
        allowed wide b d (address wide (k.getLsbD 0) a n m)=true := by
      cases b
      · exact (SiteMemory.store_permission_coverage_for (width wide) a seed _).mpr (need rfl)
      · exact SiteMemory.load_permission_coverage_for (width wide) a seed _
    obtain ⟨d,form,stat,x,data⟩ := avail
    subst a
    exact ⟨d,rfl,stat.trans run,align,(fetched_bytes ..).mpr bytes,x,(ready_iff ..).mp sp,data⟩

theorem events (p : Program) (y u : State) (h : History H) (t : NativeFields (History H))
    (wide b : Bool) (n m d : BitVec 5) (k : BitVec 1) (bytes : bytesAt (dm y) (rowWord wide b n m d k))
    (exec : y.mem.canExec y.pc 4=true) (ok : ready (dm y) n)
    (data : allowed wide b y (address wide (k.getLsbD 0) (dm y) n m)=true)
    (native : nativeStep wide b n m d (k.getLsbD 0) ⟨dm y,h⟩ t) :
    let a := address wide (k.getLsbD 0) (dm y) n m
    t.history = .inl (RegisterOffset.access wide b a)::h ∧
    stepEffects p y u = .pc y.pc :: baseEvent wide b a ::
      (if y.dit then [] else [.nonDit [packed wide (if b then y.mem else u.mem) a]]) ∧
    (stepEffects p y u).filterMap observe = [RegisterOffset.access wide b a] := by
  have frame := (normal_iff ..).mp (native.2 ok)
  have trace := fullTrace p y u wide b n m d k ((fetched_bytes ..).mpr bytes)
  rw [ite_eq_left ⟨native.1,exec,(ready_iff ..).mp ok,data⟩] at trace
  refine ⟨frame ▸ rfl,trace,?_⟩
  rw [trace]
  cases wide <;> cases b <;> cases y.dit <;> rfl

theorem native_total [VmMeta V] (wide b : Bool) (n m d : BitVec 5) (k : Bool)
    (y : CpuState O V) (h : History H) (t : NativeFields (History H)) :
    nativeStep wide b n m d k ⟨dm y,h⟩ t ↔ y.pc.toNat%4=0 ∧ (ready (dm y) n →
      t=⟨dm (doneState wide b y (address wide k (dm y) n m) d),.inl (RegisterOffset.access wide b (address wide k (dm y) n m))::h⟩) := by
  unfold nativeStep
  rw [normal_iff]
  rfl

private theorem changedPC (x : BitVec 64) : x + 4#64 ≠ x := by
  intro eq
  have undo := congrArg (fun v => v-x) eq
  change (x + 4#64) - x = x - x at undo
  rw [BitVec.add_comm x,BitVec.add_sub_cancel,BitVec.sub_self] at undo
  exact (by decide : 4#64 ≠ 0#64) undo

private theorem done_pc [VmMeta V] (wide b : Bool) (s : CpuState O V) (a : BitVec 64) (d : BitVec 5) :
    (doneState wide b s a d).pc = s.pc + 4#64 := by cases wide <;> cases b <;> rfl

/-- On an aligned entry, every failure of the shared success domain has a native successor
    whose architecture is unavailable in the original Lean Step relation. -/
theorem excluded_mismatch [VmMeta V] (p : CpuProgram O V) (y : CpuState O V) (h : History H)
    (wide b : Bool) (n m d : BitVec 5) (k : BitVec 1) (bytes : bytesAt (dm y) (rowWord wide b n m d k))
    (align : y.pc.toNat%4=0) (bad : ¬(y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧
      ready (dm y) n ∧ allowed wide b y (address wide (k.getLsbD 0) (dm y) n m)=true)) :
    ∃ t, nativeStep wide b n m d (k.getLsbD 0) ⟨dm y,h⟩ t ∧ ∀ u, Step p y u → ¬Related t u := by
  let a := address wide (k.getLsbD 0) (dm y) n m
  refine ⟨_,(native_total wide b n m d (k.getLsbD 0) y h _).mpr ⟨align,fun _ => rfl⟩,?_⟩
  intro u st rel
  have ⟨run,out⟩ := (fullStep p y u wide b n m d k ((fetched_bytes ..).mpr bytes)).mp st
  have pc := congrArg Arch.pc rel
  change (doneState wide b y a d).pc = u.pc at pc
  rw [done_pc] at pc
  apply changedPC y.pc
  refine pc.trans ?_
  rw [out]
  by_cases fetch : y.pc.toNat%4=0 ∧ y.mem.canExec y.pc 4=true
  · rw [ite_eq_left fetch]
    by_cases sp : checkRegSPAligned y (Reg.fromSPBits n)=true
    · have deny : ¬allowed wide b y (address wide (k.getLsbD 0) (dm y) n m)=true :=
        fun ok => bad ⟨run,fetch.2,(ready_iff ..).mpr sp,ok⟩
      rw [ite_eq_left sp,ite_eq_right deny]
      rfl
    · rw [ite_eq_right sp]
      rfl
  · rw [ite_eq_right fetch]

theorem rejectedSP [VmMeta V] (p : CpuProgram O V) (y : CpuState O V) (h : History H)
    (wide b : Bool) (n m d : BitVec 5) (k : BitVec 1) (bytes : bytesAt (dm y) (rowWord wide b n m d k))
    (run : y.status=.Running) (align : y.pc.toNat%4=0) (exec : y.mem.canExec y.pc 4=true)
    (bad : ¬ready (dm y) n) :
    (∀ t, nativeStep wide b n m d (k.getLsbD 0) ⟨dm y,h⟩ t) ∧
    (∀ u, Step p y u ↔ u=y.setStatus (.Exception "SP alignment fault")) := by
  refine ⟨fun _ => ⟨align,fun ok => False.elim (bad ok)⟩,fun u => ?_⟩
  have step := fullStep p y u wide b n m d k ((fetched_bytes ..).mpr bytes)
  rw [ite_eq_left ⟨align,exec⟩,ite_eq_right (fun v => bad ((ready_iff ..).mpr v))] at step
  exact step.trans (and_iff_right run)

#print axioms outcomes
#print axioms matched_entries
#print axioms events
#print axioms native_total
#print axioms excluded_mismatch
#print axioms rejectedSP
#print axioms normal_iff
end HOLBridge.RegisterOffset
