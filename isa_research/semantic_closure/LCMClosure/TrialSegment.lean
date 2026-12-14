import LCMClosure.TrialArithmetic
import EventTrials

namespace LCMClosure.TrialArithmetic
open Arm64 FreshTransfer HOLBridge HOLBridge.StatePorts HOLBridge.Multiply
open HOLBridge.DirectBranch (History)
open LCMClosure.DivisionTrace
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

abbrev afterMS (s : Arm64.State) := subtractState (quotientState s)
abbrev afterCB (s : Arm64.State) := TestBranch.doneState (afterMS s) branch

/-- Native s2n begins at the fetched MSUB after the one-sided UDIV. Both subsequent
    steps quantify over the original native history and every possible successor. -/
structure Slice (p : Program) (s : Arm64.State) (h : History H) where
  divide : ∀ u, Step p s u ↔ u=quotientState s
  subtract : ∀ v, Step p (quotientState s) v ↔ v=afterMS s
  jump : ∀ v, Step p (afterMS s) v ↔ v=afterCB s
  nativeSub : ∀ v, Multiply.nativeStep (PrimeCover.kind .sub) (PrimeCover.rn .sub)
    (PrimeCover.rm .sub) (PrimeCover.rd .sub) (PrimeCover.ra .sub) ⟨dm (quotientState s),h⟩ v ↔
    v=⟨dm (afterMS s),h⟩
  nativeBranch : ∀ v, TestBranch.nativeStep branch ⟨dm (afterMS s),h⟩ v ↔
    v=⟨dm (afterCB s),.inl ⟨(afterMS s).pc,(afterCB s).pc,TestBranch.taken branch (dm (afterMS s))⟩::h⟩

private theorem at_site (s : Arm64.State) (code : FreshA64.Application.CodeLoaded (project s).mem)
    (i : Fin 41) : s.mem.read32 (FreshTransfer.site i).toBitVec=(raw i).toBitVec := by
  rw [fetch_bytes]
  exact congrArg UInt32.toBitVec ((code i).trans (words_match i))

theorem slice (p : Program) (s : Arm64.State) (h : History H) {n d : Nat}
    (start : RoundSix.AtTrial s n d) : Slice p s h := by
  let b := quotientState s
  let c := afterMS s
  have bl : b.pc=(FreshTransfer.site 22).toBitVec := (next_pc _ start.pc).1
  have cl : c.pc=(FreshTransfer.site 23).toBitVec := (next_pc _ start.pc).2
  have smem : b.mem=s.mem := rfl
  have cmem : c.mem=s.mem := rfl
  have bal : b.pc.toNat%4=0 := bl ▸ aligned 22
  have cal : c.pc.toNat%4=0 := cl ▸ aligned 23
  have bf : b.mem.canExec b.pc 4=true := by rw [smem,bl]; exact start.grants.code 22
  have cf : c.mem.canExec c.pc 4=true := by rw [cmem,cl]; exact start.grants.code 23
  have rb : b.status=.Running := start.running
  have rc : c.status=.Running := start.running
  have ms : FamilyMemory.bytesAt (dm b) (PrimeCover.physical .sub) := by
    apply (FamilyMemory.fetched_bytes ..).mp
    rw [smem,bl,at_site _ start.image 22]
    decide +kernel
  have cb : FamilyMemory.bytesAt (dm c) (TestBranch.word branch) := by
    apply (FamilyMemory.fetched_bytes ..).mp
    rw [cmem,cl,at_site _ start.image 23]
    decide +kernel
  have domain := (UnsignedDivision.original_fields 11 12 13).1
  have op := (UnsignedDivision.original_fields 11 12 13).2.1
  have al : s.pc.toNat%4=0 := start.pc ▸ (by decide)
  have go : s.mem.canExec s.pc 4=true := start.pc ▸ start.grants.code 21
  obtain ⟨hs,u,ns,ds,rel,_,hist,_,_⟩ :=
    PrimeCover.source_step .sub p b h bl ms rb bf
  have full : ∀ v, Step p b v ↔ v=c := by
    intro v
    have sem := Multiply.fullStep p b v (PrimeCover.kind .sub) (PrimeCover.rn .sub)
      (PrimeCover.rm .sub) (PrimeCover.rd .sub) (PrimeCover.ra .sub) ((PrimeCover.field_words .sub).symm ▸ ms)
    simp only [rb,bal,bf,true_and,ite_true] at sem
    exact sem
  have eu := (full u).mp ((ds u).mpr rfl)
  have eh : hs=⟨dm c,h⟩ := by
    rcases hs with ⟨a,h'⟩
    change a=dm u at rel
    change h'=h at hist
    rw [rel,hist,eu]
  refine ⟨?_, full, ?_, ?_, ?_⟩
  · intro u
    have law := Division.fullStep p s u _ domain ((FamilyMemory.fetched_bytes ..).mp start.word)
    rw [Division.outcome,ite_eq_left ⟨al,go⟩] at law
    change Division.divOp (Division.code (UnsignedDivision.word 11 12 13))=some false at op
    rw [op] at law
    exact law.trans (and_iff_right start.running)
  · intro v
    simpa only [rc,cal,cf,true_and,ite_true] using TestBranch.fullStep p c v branch cb
  · intro v; exact (ns v).trans ((congrArg (v=·) eh).to_iff)
  · intro v
    exact (and_iff_right cal).trans (TestBranch.graph_iff c h branch v)

end LCMClosure.TrialArithmetic
