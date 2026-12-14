import NarrowWritebackTerms
import NarrowWritebackAction
import NarrowMemoryTransfer
import WritebackTransfer

namespace HOLBridge.Physical.NWB
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (ready bytesAt)
open HOLBridge.NarrowWriteback (word)
open HOLBridge.Writeback (newBase address separate)
set_option maxRecDepth 64000
set_option maxHeartbeats 1200000

def original : Bool → Bool → Bool → Bool → Expr [] P
  | false,false,false,false => postBstore
  | false,false,false,true => postBload
  | false,false,true,false => postBsignedX
  | false,false,true,true => postBsignedW
  | false,true,false,false => postHstore
  | false,true,false,true => postHload
  | false,true,true,false => postHsignedX
  | false,true,true,true => postHsignedW
  | true,false,false,false => preBstore
  | true,false,false,true => preBload
  | true,false,true,false => preBsignedX
  | true,false,true,true => preBsignedW
  | true,true,false,false => preHstore
  | true,true,false,true => preHload
  | true,true,true,false => preHsignedX
  | true,true,true,true => preHsignedW
def guard : Bool → Bool → Bool → Bool → Expr [] (I ⇒ₚ Disp9 ⇒ₚ I ⇒ₚ St ⇒ₚ St ⇒ₚ P)
  | false,false,false,false => postBstoreGuard
  | false,false,false,true => postBloadGuard
  | false,false,true,false => postBsignedXGuard
  | false,false,true,true => postBsignedWGuard
  | false,true,false,false => postHstoreGuard
  | false,true,false,true => postHloadGuard
  | false,true,true,false => postHsignedXGuard
  | false,true,true,true => postHsignedWGuard
  | true,false,false,false => preBstoreGuard
  | true,false,false,true => preBloadGuard
  | true,false,true,false => preBsignedXGuard
  | true,false,true,true => preBsignedWGuard
  | true,true,false,false => preHstoreGuard
  | true,true,false,true => preHloadGuard
  | true,true,true,false => preHsignedXGuard
  | true,true,true,true => preHsignedWGuard
def outcome : Bool → Bool → Bool → Bool → Expr [] (I ⇒ₚ Disp9 ⇒ₚ I ⇒ₚ St ⇒ₚ St ⇒ₚ P)
  | false,false,false,false => postBstoreOutcome
  | false,false,false,true => postBloadOutcome
  | false,false,true,false => postBsignedXOutcome
  | false,false,true,true => postBsignedWOutcome
  | false,true,false,false => postHstoreOutcome
  | false,true,false,true => postHloadOutcome
  | false,true,true,false => postHsignedXOutcome
  | false,true,true,true => postHsignedWOutcome
  | true,false,false,false => preBstoreOutcome
  | true,false,false,true => preBloadOutcome
  | true,false,true,false => preBsignedXOutcome
  | true,false,true,true => preBsignedWOutcome
  | true,true,false,false => preHstoreOutcome
  | true,true,false,true => preHloadOutcome
  | true,true,true,false => preHsignedXOutcome
  | true,true,true,true => preHsignedWOutcome

def numeral (pre h sg b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) : Nat :=
  (if h then 2013265920 else 939524096) + (if sg then 8388608 else 0) + (if b then 4194304 else 0) +
  (if pre then 3072 else 1024) + (i.toNat*4096+(n.toNat*32+d.toNat))

private theorem cat (x : BitVec j) (y : BitVec k) : (x++y).toNat=x.toNat*2^k+y.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]

theorem numeric (pre h sg b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) :
    numeral pre h sg b n i d=(word pre h sg b n i d).toNat := by
  unfold word
  simp only [@cat 27 5,@cat 22 5,@cat 20 2,@cat 11 9]
  cases pre <;> cases h <;> cases sg <;> cases b <;> simp [numeral,NarrowWriteback.high,Writeback.tag] <;> omega

theorem guard_iff (pre h sg b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s t : State) :
    interpret (guard pre h sg b) R n i d s t ↔ bytesAt s.arch (word pre h sg b n i d) := by
  have form : interpret (guard pre h sg b) R n i d s t ↔
      MulFamily.byteGuard s.arch (BitVec.ofNat 32 (numeral pre h sg b n i d)) := by cases pre <;> cases h <;> cases sg <;> cases b <;> rfl
  rw [form,numeric,BitVec.ofNat_toNat,BitVec.setWidth_eq,MulFamily.byteGuard_iff]


private def after (pre h sg b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s : State) : State :=
  WB.updatedBase n (newBase s.arch n i) (Narrow.postAt h sg b (if pre then s.arch.regs n + i.signExtend 64 else s.arch.regs n) d s)

theorem exact_wires (pre h sg b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 9)
    (d : BitVec 5) (s t : State) : interpret (outcome pre h sg b) R n i d s t ↔ s.arch.pc.toNat%4=0 ∧
      (ready s.arch n ∧ separate n d → after pre h sg b n i d s=t) := by
  cases pre <;> cases h <;> cases sg <;> cases b <;> rfl

theorem outcome_static (pre h sg b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 9)
    (d : BitVec 5) (s t : State) : interpret (outcome pre h sg b) R n i d s t ↔
    interpret (outcome pre h sg b) (fun _ _ => False) n i d s t := (exact_wires ..).trans (exact_wires ..).symm

theorem outcome_iff [VmMeta Meta] (pre h sg b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 9)
    (d : BitVec 5) (s : CpuState O Meta) (hist : History) (t : State) :
    interpret (outcome pre h sg b) R n i d ⟨dm s,hist⟩ t ↔ s.pc.toNat%4=0 ∧
    (ready (dm s) n ∧ separate n d → t=⟨dm (NarrowWriteback.finish pre h sg b n i d s),Narrow.event h sg b (address pre (dm s) n i)::hist⟩) := by
  rw [exact_wires]
  apply and_congr Iff.rfl
  apply imp_congr_right
  intro _
  have ea : (if pre then (dm s).regs n + i.signExtend 64 else (dm s).regs n)=address pre (dm s) n i := by
    cases pre <;> simp [address]
  rw [after,Narrow.post_at]
  change (WB.updatedBase _ _ ⟨dm (NarrowMemory.doneState _ _ _ _ _ _),Narrow.event _ _ _ _::_⟩=t) ↔ _
  rw [ea]
  unfold NarrowWriteback.finish
  rw [Writeback.write_base]
  exact eq_comm

#print axioms guard_iff
#print axioms exact_wires
#print axioms outcome_iff
end HOLBridge.Physical.NWB
