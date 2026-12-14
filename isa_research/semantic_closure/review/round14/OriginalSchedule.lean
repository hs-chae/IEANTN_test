import MeasuredRoute
import Visible

namespace RoundFourteen
open Arm64 FreshTransfer

def atPC (pc n d : BitVec 64) : List Event :=
  if pc == 0x40003c then [⟨.bound,.ofBitVec n,.ofBitVec d⟩] else
  if pc == 0x400054 then [⟨.test,.ofBitVec n,.ofBitVec d⟩] else
  if pc == 0x400064 then [⟨.guard,.ofBitVec n,.ofBitVec d⟩] else []

/-- Read the preceding original effect PC and both actual UDIV operands. -/
def observe : BitVec 64 → List RoundSeven.Token → List Event
  | _, [] => []
  | _, .pc pc :: xs => observe pc xs
  | pc, .div n d :: xs => atPC pc n d ++ observe pc xs

private theorem source_data (i : Fin 41) (s : State) (pc : s.pc=(site i).toBitVec)
    (xs : List RoundSeven.Token) :
    observe s.pc ((RoundSeven.data i s).toList ++ xs) =
      emit (project s) ++ observe s.pc xs := by
  unfold emit
  change _ = (if UInt64.ofBitVec s.pc == 0x40003c then _ else
    if UInt64.ofBitVec s.pc == 0x400054 then _ else
    if UInt64.ofBitVec s.pc == 0x400064 then _ else _) ++ _
  rw [pc]
  fin_cases i <;> rfl

theorem original_walk (p : Program) {a b : FreshA64.State} {l : List Event}
    (path : Walk l a b) (loaded : FreshA64.Application.CodeLoaded a.mem)
    (s : State) (rel : project s=a) (run : s.status=.Running) (grants : Grants s.mem) :
    ∃ t tr, RoundSeven.Auth p s t tr ∧ project t=b ∧
      ∀ before, observe before (RoundSeven.tags tr)=l := by
  induction path generalizing s with
  | refl a => exact ⟨s,[],.refl _,rel,fun _ => rfl⟩
  | cons live _ checked _ ih =>
    subst_vars
    obtain ⟨j,h⟩ := checked_edge _ _ loaded (checked tight tight_OK)
    have pc : s.pc=(site j).toBitVec := congrArg UInt64.toBitVec h.pc
    have hf := fetch_for_site p s j (pc ▸ aligned j) (pc ▸ grants.code j) h.image
    have ok : StoreOK j s := by
      intro atStore
      obtain ⟨k,addr⟩ := h.store atStore
      have equ : FreshA64.Application.slot k.val=FreshTransfer.slot k := by
        simp only [FreshA64.Application.slot,FreshTransfer.slot,Nat.toUInt64,UInt64.ofNat_add]; rfl
      have e := congrArg UInt64.toBitVec (addr.trans equ)
      change s.regs.read 4 + (s.regs.read 0 <<< 3) = (FreshTransfer.slot k).toBitVec at e
      rw [e]; exact grants.output k
    obtain ⟨corr,frame,perm⟩ := agree_at j s ok
    let next := execInstPure (dmInstr j) s
    have edge : Step p s next := .exec run hf (FreshTransfer.decodes j).2.2
    obtain ⟨t,tr,rest,eq,read⟩ := ih h.loaded next (corr.trans h.exec)
      ((congrArg Prod.fst frame).trans run) (grants.transport perm)
    refine ⟨t,_,.step j pc run loaded grants hf edge rest,eq,?_⟩
    intro before
    rw [RoundSeven.tags,List.filterMap_append]
    change observe before (RoundSeven.tags _ ++ RoundSeven.tags tr)=_
    rw [RoundSeven.site_tags p _ _ j hf]
    change observe s.pc ((RoundSeven.data j s).toList ++ _) = _
    rw [source_data j s pc,read]

def schedule := rowsLog 3273 FreshA64.Application.expected

theorem first_schedule (p : Program) (s : State) (entry : FreshA64.Application.Entry (project s))
    (run : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, RoundSix.First p s f tr ∧
      (∀ t es, RoundSix.First p s t es → t=f ∧ es=tr) ∧
      (∀ before, observe before (RoundSeven.tags tr)=schedule) ∧
      RoundSeven.receipt.Nodup ∧ RoundSeven.receipt.length=15244 ∧
      ∀ item ∈ RoundSeven.receipt, item ∈ RoundSeven.index tr := by
  obtain ⟨b,path,stop⟩ := measured_return _ entry
  obtain ⟨t,es,auth,eq,log⟩ := original_walk p path entry.2.1 s rfl run grants
  have hit := congrArg UInt64.toBitVec ((congrArg FreshA64.State.pc eq).trans stop)
  have first := RoundSeven.first_of_auth auth hit
  obtain ⟨f,tr,orig,_,only,dist,len,sparse⟩ := RoundSeven.visible_receipt p s entry run grants
  obtain ⟨rfl,rfl⟩ := only _ _ first
  exact ⟨_,_,orig,only,log,dist,len,sparse⟩

#print axioms first_schedule
end RoundFourteen
