import LCMClosure.ThreeStores
import MemoryFormulaTransfer

namespace LCMClosure.PhysicalStoreSite
open Arm64 HOLBridge HOLBridge.StatePorts HOLBridge.Physical
variable {O V : Type} [VmMeta V]

/-- The relation named by the fetched site theorem, restricted to its original byte guard. -/
def native (s t : Physical.State) : Prop := SiteMemory.image false s.arch ∧ MemSite.sourceStep false s t

theorem original : interpret (MemSite.original false) native := by
  apply (MemSite.exact_original ..).mpr
  intro s t image
  exact and_iff_right image

theorem original_unique {R : Physical.State → Physical.State → Prop}
    (proof : interpret (MemSite.original false) R) (s t : Physical.State) (image : SiteMemory.image false s.arch) :
    R s t ↔ native s t := ((MemSite.exact_original ..).mp proof s t image).trans (and_iff_right image).symm

/-- Conditions are expressed entirely in the entry state and platform configuration. -/
def Granted (d : CpuState O V) (align : Bool) := d.pc.toNat%4=0 ∧ d.pc.toNat+4 ≤ 2^48 ∧
  d.mem.canExec d.pc 4=true ∧ (align=false ∨ (SiteMemory.ea d).toNat%8=0) ∧
  (SiteMemory.ea d).toNat+8 ≤ 2^48 ∧ d.mem.canWrite (SiteMemory.ea d) 8=true

instance (d : CpuState O V) (align : Bool) : Decidable (Granted d align) := by
  unfold Granted
  infer_instance

private theorem fresh (d : CpuState O V) (x : FreshA64.State) (obs : ArchitecturalEq (FreshTransfer.project d) x)
    (align : Bool) (bytes : d.mem.read32 d.pc=SiteMemory.raw false) :
    FreshA64.stepIn (translatedMap d.mem align) x =
      if Granted d align then some (FreshA64.exec (.strReg 11 4 0 true) x) else none := by
  have eqn := Store.checked_step d x obs align 4 0 11 1 bytes
  change FreshA64.stepIn (translatedMap d.mem align) x = (if d.pc.toNat%4=0 ∧ d.pc.toNat+4 ≤ 2^48 ∧
    d.mem.canExec d.pc 4=true ∧ (4#5≠31#5) ∧ (align=false ∨ (SiteMemory.ea d).toNat%8=0) ∧
    (SiteMemory.ea d).toNat+8 ≤ 2^48 ∧ d.mem.canWrite (SiteMemory.ea d) 8=true then
    some (FreshA64.exec (.strReg 11 4 0 true) x) else none) at eqn
  rw [eqn]
  by_cases ok : Granted d align
  · obtain ⟨pa,pr,ex,da,dr,wr⟩ := ok
    rw [ite_eq_left (show _ from ⟨pa,pr,ex,(by decide : 4#5≠31#5),da,dr,wr⟩),
        ite_eq_left (show Granted d align from ⟨pa,pr,ex,da,dr,wr⟩)]
  · rw [ite_eq_right (fun ⟨pa,pr,ex,_,da,dr,wr⟩ => ok ⟨pa,pr,ex,da,dr,wr⟩),ite_eq_right ok]

/-- Every original and independent successor, including permission faults and failed fetches. -/
theorem outcomes (p : CpuProgram O V) (s : Physical.State) (d : CpuState O V) (x : FreshA64.State)
    (align : Bool) (rel : Related s d) (obs : ArchitecturalEq (FreshTransfer.project d) x)
    (img : SiteMemory.image false s.arch) :
    (∀ t, native s t ↔ d.pc.toNat%4=0 ∧
      t=⟨dm (SiteMemory.success false d),MemSite.event false (SiteMemory.ea d)::s.history⟩) ∧
    (∀ u, Step p d u ↔ d.status=.Running ∧ u=(if d.pc.toNat%4=0 ∧ d.mem.canExec d.pc 4=true then
      if d.mem.canWrite (SiteMemory.ea d) 8 then SiteMemory.success false d
      else d.setStatus (.Exception "permission fault") else {d with status:=.Halted})) ∧
    FreshA64.stepIn (translatedMap d.mem align) x =
      (if Granted d align then some (FreshA64.exec (.strReg 11 4 0 true) x) else none) := by
  obtain ⟨a,h⟩ := s
  change a=dm d at rel
  subst a
  have bytes := (SiteMemory.raw_image d false).mpr img
  exact ⟨fun t => (and_iff_right img).trans (MemSite.deterministic false d h t),
    fun u => SiteMemory.step p d u false bytes, fresh d x obs align bytes⟩

def CorrespondUsing (R : Physical.State → Physical.State → Prop) (p : CpuProgram O V) (s : Physical.State) (d : CpuState O V) (x : FreshA64.State) (align : Bool) :=
  let ind := fun v => FreshA64.stepIn (translatedMap d.mem align) x = some v
  let common := fun t u v => R s t ∧ Step p d u ∧ ind v ∧ Related t u ∧ ArchitecturalEq (FreshTransfer.project u) v
  (∀ t, R s t → ∃ u v, common t u v) ∧ (∀ u, Step p d u → ∃ t v, common t u v) ∧
  (∀ v, ind v → ∃ t u, common t u v)

abbrev Correspond (p : CpuProgram O V) := CorrespondUsing native p

theorem sharp (p : CpuProgram O V) (s : Physical.State) (d : CpuState O V) (x : FreshA64.State)
    (align : Bool) (rel : Related s d) (obs : ArchitecturalEq (FreshTransfer.project d) x)
    (img : SiteMemory.image false s.arch) : Correspond p s d x align ↔
      (d.status=.Running ∧ Granted d align) ∨ (d.pc.toNat%4≠0 ∧ d.status≠.Running) := by
  classical
  obtain ⟨nt,dt,ft⟩ := outcomes p s d x align rel obs img
  let t : Physical.State := ⟨dm (SiteMemory.success false d), MemSite.event false (SiteMemory.ea d)::s.history⟩
  constructor
  · intro cover
    by_cases pa : d.pc.toNat%4=0
    · obtain ⟨u,v,_,du,fv,_⟩ := cover.1 t ((nt _).mpr ⟨pa,rfl⟩)
      refine .inl ⟨((dt _).mp du).1,?_⟩
      by_contra bad
      simp [ft,bad] at fv
    · refine .inr ⟨pa,fun run => ?_⟩
      obtain ⟨t,_,ht,_⟩ := cover.2.1 _ ((dt _).mpr ⟨run,rfl⟩)
      exact pa ((nt _).mp ht).1
  · rintro (⟨run,g⟩|⟨noalign,stopped⟩)
    · obtain ⟨pa,pr,ex,da,dr,wr⟩ := g
      have ds (u : CpuState O V) : Step p d u ↔ u=SiteMemory.success false d := by
        simpa [pa,ex,wr,run] using dt u
      have ns (u : Physical.State) : native s u ↔ u=t := (nt u).trans (and_iff_right pa)
      have img' : SiteMemory.image false (dm d) := rel ▸ img
      have raw := (SiteMemory.raw_image d false).mpr img'
      obtain ⟨d',x',unique,fs,eqv,_⟩ := Store.common_successors p d x obs align 4 0 11 1 raw run pa pr ex (by decide) da dr wr
      have dh := (ds _).mp ((unique _).mpr rfl)
      subst d'
      have ns0 := (ns t).mpr rfl
      have ds0 := (ds _).mpr rfl
      have result := And.intro ns0 (And.intro ds0 (And.intro fs (And.intro (show Related t (SiteMemory.success false d) from rfl) eqv)))
      refine ⟨fun a ha => ?_,fun b hb => ?_,fun c hc => ?_⟩
      · obtain rfl := (ns _).mp ha
        exact ⟨_,_,result⟩
      · obtain rfl := (ds _).mp hb
        exact ⟨_,_,result⟩
      · obtain rfl := Option.some.inj (hc.symm.trans fs)
        exact ⟨_,_,result⟩
    · have ng : ¬ Granted d align := fun g => noalign g.1
      exact ⟨fun t h => (noalign ((nt t).mp h).1).elim,fun u h => (stopped ((dt u).mp h).1).elim,
        fun v h => by simp [ft,ng] at h⟩

/-- A representative of the checked original whole formula exists; every relation
    satisfying that same formula gives the identical three-way comparison on its bytes. -/
theorem full_original (p : CpuProgram O V) (s : Physical.State) (d : CpuState O V) (x : FreshA64.State)
    (align : Bool) (rel : Related s d) (obs : ArchitecturalEq (FreshTransfer.project d) x)
    (img : SiteMemory.image false s.arch) :
    interpret (MemSite.original false) native ∧
    ∀ R, interpret (MemSite.original false) R → (CorrespondUsing R p s d x align ↔
      (d.status=.Running ∧ Granted d align) ∨ (d.pc.toNat%4≠0 ∧ d.status≠.Running)) := by
  refine ⟨original,fun R proof => ?_⟩
  have agree (t : Physical.State) := original_unique proof s t img
  unfold CorrespondUsing
  simp only [agree]
  exact sharp p s d x align rel obs img

theorem observations (p : Program) (s t : Physical.State) (d u : Arm64.State) (rel : Related s d)
    (st : native s t) : t.history=MemSite.event false (SiteMemory.ea d)::s.history ∧
    stepEffects p d u=.pc d.pc :: (if d.mem.canExec d.pc 4=true ∧ d.mem.canWrite (SiteMemory.ea d) 8=true
      then SiteMemory.baseEvent false (SiteMemory.ea d)::(if d.dit then [] else
        [.nonDit [SiteMemory.packed u.mem (SiteMemory.ea d)]]) else []) := by
  obtain ⟨a,h⟩ := s
  change a=dm d at rel
  subst a
  exact MemSite.observations false p d u t h st.1 st.2

omit [VmMeta V] in
/-- A physical entry with arbitrary history and chosen Linux private fields, and an
    independent representative of the same complete architecture. -/
theorem from_native (s : Physical.State) (seed : CpuState O V) (attrs : BitVec 64 → Option (Perm × V)) :
    ∃ (d : CpuState O V) (x : FreshA64.State), Related s d ∧
      ArchitecturalEq (FreshTransfer.project d) x ∧
      (∀ i, d.mem.perm i=(attrs i).map Prod.fst) ∧ FreshTransfer.extra d=FreshTransfer.extra seed := by
  obtain ⟨form,perms,_⟩ := dm_onto s.arch seed attrs
  exact ⟨_,_,form.symm,ArchitecturalEq.refl _,perms,rfl⟩

theorem from_independent (x : FreshA64.State) (map : FreshA64.FlatMap) (seed : CpuState Unit Unit)
    (history : Physical.History) :
    (∃ (s : Physical.State) (d : CpuState Unit Unit), Related s d ∧ s.history=history ∧
      ArchitecturalEq (FreshTransfer.project d) x ∧ translatedMap d.mem map.alignData=map ∧
      FreshTransfer.extra d=FreshTransfer.extra seed) ↔ Coherent map := by
  refine ⟨?_,?_⟩
  · rintro ⟨_,d,_,_,_,h,_⟩
    exact h ▸ map_coherent d.mem map.alignData
  · intro h
    obtain ⟨d,obs,m,side⟩ := (fresh_coverage x map seed).mpr h
    exact ⟨⟨dm d,history⟩,d,rfl,rfl,obs,m,side⟩

omit [VmMeta V] in
theorem from_linux (d : CpuState O V) (h : Physical.History) :
    ∃ (s : Physical.State) (x : FreshA64.State), Related s d ∧ s.history=h ∧
      ArchitecturalEq (FreshTransfer.project d) x :=
  ⟨⟨dm d,h⟩,_,rfl,rfl,ArchitecturalEq.refl _⟩

end LCMClosure.PhysicalStoreSite
