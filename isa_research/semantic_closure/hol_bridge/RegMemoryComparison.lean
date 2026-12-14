import RegMemoryFormulaTransfer

namespace HOLBridge.Physical.RegMemory
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.Physical.MemSite (pack unpack unpack_eq unpack_pack)
open HOLBridge.FamilyMemory (rowWord bytesAt ready fetched_bytes)
open HOLBridge.RegisterOffset (address allowed doneState)

private theorem scale_bit (k : Bool) : (scale k).getLsbD 0=k := by cases k <;> rfl

/-- The imported original proposition fixes all native successors, including the
    arbitrary successor resulting from an unaligned stack pointer. -/
theorem native_total [VmMeta Meta] (w b k : Bool) (n m d : BitVec 5) (y : CpuState O Meta)
    (h : History) (t : State) :
    sourceStep w b k n m d ⟨dm y,h⟩ t ↔ y.pc.toNat%4=0 ∧ (ready (dm y) n →
      t=⟨dm (doneState w b y (address w k (dm y) n m) d),event w b (address w k (dm y) n m)::h⟩) := by
  unfold sourceStep
  rw [outcome_iff]
  change RegisterOffset.nativeStep w b n m d k ⟨dm y,h.map EventPorts.toMem⟩ (unpack t) ↔ _
  rw [RegisterOffset.native_total,unpack_eq]
  simp [pack,event,List.map_map,Function.comp_def,EventPorts.mem_right]

/-- Agreement of the complete projected successor sets, for arbitrary operands,
    permissions and run status in both machines. -/
theorem original_comparison_iff [VmMeta Meta] (w b k : Bool) (R : State → State → Prop)
    (proof : interpret (original w b k) R) (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (n m d : BitVec 5) (rel : Related s y) (image : bytesAt s.arch (rowWord w b n m d (scale k))) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧
      (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧
       allowed w b y (address w k s.arch n m)=true else y.status≠.Running := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  let s : State := ⟨dm y,h⟩
  have port (t : State) := ((exact_original w b k R).mp proof n m d s t image).trans
    (outcome_iff w b k _ n m d s t)
  have fetched := (fetched_bytes y _).mpr image
  by_cases aligned : y.pc.toNat%4=0
  · rw [ite_eq_left aligned]
    constructor
    · intro bi
      apply Classical.byContradiction
      intro bad
      -- Only the address argument of the shared domain uses the scale bit.
      have bad' : ¬(y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready (dm y) n ∧
          allowed w b y (address w ((scale k).getLsbD 0) (dm y) n m)=true) := by rw [scale_bit]; exact bad
      obtain ⟨t,nt,miss⟩ := RegisterOffset.excluded_mismatch p y (h.map EventPorts.toMem)
        w b n m d (scale k) image aligned bad'
      rw [scale_bit] at nt
      obtain ⟨u,st,matchState⟩ := bi.1 (pack t) ((port _).mpr (by rw [unpack_pack]; exact nt))
      exact miss u st matchState
    · rintro ⟨run,exec,ok,acc⟩
      have both := RegisterOffset.outcomes p (unpack s) y w b n m d (scale k) rfl image run aligned exec ok
        (by rw [scale_bit]; exact acc)
      simp only [scale_bit] at both
      refine ⟨fun t nt => both.1 (unpack t) ((port t).mp nt),?_⟩
      intro u st
      obtain ⟨t,nt,matchState⟩ := both.2 u st
      exact ⟨pack t,(port _).mpr (by rw [unpack_pack]; exact nt),matchState⟩
  · rw [ite_eq_right aligned]
    constructor
    · intro bi run
      obtain ⟨t,nt,_⟩ := bi.2 _ ((noFetchStep p y _ run (.inl aligned)).mpr rfl)
      exact aligned ((port t).mp nt).1
    · intro stop
      exact ⟨fun t nt => False.elim (aligned ((port t).mp nt).1),fun u st =>
        False.elim (stop ((RegisterOffset.fullStep p y u w b n m d (scale k) fetched).mp st).1)⟩

theorem observations (w b k : Bool) (R : State → State → Prop) (proof : interpret (original w b k) R)
    (p : Program) (y u : Arm64.State) (n m d : BitVec 5) (h : History) (t : State)
    (image : bytesAt (dm y) (rowWord w b n m d (scale k))) (step : R ⟨dm y,h⟩ t) :
    let a := address w k (dm y) n m
    (ready (dm y) n → t.history=event w b a :: h) ∧
    stepEffects p y u = .pc y.pc :: (if y.mem.canExec y.pc 4=true ∧
        checkRegSPAligned y (Reg.fromSPBits n)=true ∧ allowed w b y a=true then
      RegisterOffset.baseEvent w b a :: (if y.dit then [] else
        [.nonDit [RegisterOffset.packed w (if b then y.mem else u.mem) a]]) else []) := by
  have total := (native_total ..).mp (((exact_original ..).mp proof n m d _ t image).mp step)
  refine ⟨fun ok => congrArg NativeFields.history (total.2 ok),?_⟩
  simpa only [scale_bit,total.1,true_and] using
    RegisterOffset.fullTrace p y u w b n m d (scale k) ((fetched_bytes ..).mpr image)

#print axioms original_comparison_iff
#print axioms native_total
#print axioms observations
end HOLBridge.Physical.RegMemory
