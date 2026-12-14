import NarrowMemoryFormulaTerms
import NarrowMemoryAction
import ImmMemoryComparison

namespace HOLBridge.Physical.Narrow
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt ready zr updated)
open HOLBridge.NarrowMemory (word offset address size length allowed doneState)
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000

def original : Bool → Bool → Bool → Expr [] P
  | false,false,false => bnStore | false,false,true => bnLoad | false,true,false => bsX | false,true,true => bsW
  | true,false,false => hnStore | true,false,true => hnLoad | true,true,false => hsX | true,true,true => hsW
def guard : Bool → Bool → Bool → Expr [] (I ⇒ₚ Imm ⇒ₚ I ⇒ₚ St ⇒ₚ St ⇒ₚ P)
  | false,false,false => bnStoreGuard | false,false,true => bnLoadGuard | false,true,false => bsXGuard | false,true,true => bsWGuard
  | true,false,false => hnStoreGuard | true,false,true => hnLoadGuard | true,true,false => hsXGuard | true,true,true => hsWGuard
def outcome : Bool → Bool → Bool → Expr [] (I ⇒ₚ Imm ⇒ₚ I ⇒ₚ St ⇒ₚ St ⇒ₚ P)
  | false,false,false => bnStoreOutcome | false,false,true => bnLoadOutcome | false,true,false => bsXOutcome | false,true,true => bsWOutcome
  | true,false,false => hnStoreOutcome | true,false,true => hnLoadOutcome | true,true,false => hsXOutcome | true,true,true => hsWOutcome

def numeral (h s b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) :=
  (if h then 2030043136 else 956301312) + (if s then 8388608 else 0) + (if b then 4194304 else 0) +
  (i.toNat*1024 + (n.toNat*32+d.toNat))

private theorem cat (x : BitVec j) (y : BitVec k) : (x++y).toNat=x.toNat*2^k+y.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]

theorem numeric (h s b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) :
    numeral h s b n i d=(word h s b n i d).toNat := by
  unfold word
  simp only [@cat 27 5,@cat 22 5,@cat 10 12]
  cases h <;> cases s <;> cases b <;> simp [numeral] <;> omega

theorem guard_iff (h sg b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) (s t : State) :
    interpret (guard h sg b) R n i d s t ↔ bytesAt s.arch (word h sg b n i d) := by
  have form : interpret (guard h sg b) R n i d s t ↔
      MulFamily.byteGuard s.arch (BitVec.ofNat 32 (numeral h sg b n i d)) := by
    cases h <;> cases sg <;> cases b <;> rfl
  rw [form,numeric,BitVec.ofNat_toNat,BitVec.setWidth_eq,MulFamily.byteGuard_iff]

private def srcOffset (h : Bool) (i : BitVec 12) : BitVec 64 :=
  if h then BitVec.ofNat 64 (2*i.toNat) else i.zeroExtend 64
private theorem srcOffset_eq (h : Bool) (i : BitVec 12) : srcOffset h i=offset h i := by
  cases h
  · simp [srcOffset,offset]
  · apply BitVec.eq_of_toNat_eq
    simp [srcOffset,offset,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.shiftLeft_eq,Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans i.isLt (by decide : 2^12<2^64))]

private def extend (sign w32 : Bool) (x : BitVec j) : BitVec 64 :=
  if sign then (if w32 then (x.signExtend 32).zeroExtend 64 else x.signExtend 64)
  else (x.zeroExtend 32).zeroExtend 64
private def loaded (half sign b : Bool) (m : BitVec 64 → BitVec 8) (a : BitVec 64) : BitVec 64 :=
  if half then extend sign b (m (a+1) ++ m a) else extend sign b (m a)
private def patch (half : Bool) (a v : BitVec 64) (m : BitVec 64 → BitVec 8) (q : BitVec 64) :=
  if half then
    let x := (v.truncate 32).truncate 16
    if (q-a).toNat<2 then x.extractLsb' (8*(q-a).toNat) 8 else m q
  else if q=a then (v.truncate 32).truncate 8 else m q

def event (half sign b : Bool) (a : BitVec 64) : EventPorts.Payload :=
  .inl (if sign || b then .inl (a,length half) else .inr (a,length half))

private def post (half sign b : Bool) (off : BitVec 64) (n d : BitVec 5) (s : State) : State :=
  let a := s.arch.regs n + off
  let m := s.arch.bytes
  let regs := if sign || b then updated s.arch.regs d (loaded half sign b m a) else s.arch.regs
  let bytes := if sign || b then m else patch half a (zr s.arch d) m
  ⟨⟨s.arch.pc+4,regs,s.arch.vectors,s.arch.flags,bytes⟩,event half sign b a :: s.history⟩

theorem exact_wires (half sign b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 12)
    (d : BitVec 5) (s t : State) : interpret (outcome half sign b) R n i d s t ↔ s.arch.pc.toNat%4=0 ∧
      (ready s.arch n → post half sign b (offset half i) n d s=t) := by
  rw [←srcOffset_eq]
  cases half <;> cases sign <;> cases b <;> rfl

private theorem write8_read [VmMeta Meta] (m : Mem Meta) (a q : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 q=if q=a then v else m.read8 q := by
  by_cases eq : q=a <;> simp [Mem.write8,Mem.read8,eq]

private theorem patch_correct [VmMeta Meta] (h : Bool) (m : Mem Meta) (a v : BitVec 64) :
    patch h a v m.read8 = (m.writeSized (size h) a v).read8 := by
  funext q
  cases h
  · simpa [patch,size,Mem.writeSized] using (write8_read m a q (v.truncate 8)).symm
  · change (if (q-a).toNat<2 then ((v.truncate 32).truncate 16).extractLsb' (8*(q-a).toNat) 8 else _) = _
    simp only [size,↓reduceIte,Mem.writeSized,Mem.write16,BitVec.add_zero,write8_read]
    by_cases small : (q-a).toNat<2
    · have choice : (q-a).toNat=0 ∨ (q-a).toNat=1 := by omega
      rcases choice with zero|one
      · have z : q-a=0#64 := BitVec.eq_of_toNat_eq zero
        have eq : q=a := by rw [←BitVec.sub_add_cancel q a,z,BitVec.zero_add]
        subst q
        simp +decide [BitVec.sub_self,BitVec.truncate]
      · have delta : q-a=1#64 := BitVec.eq_of_toNat_eq one
        have eq : q=a+1#64 := by rw [←BitVec.sub_add_cancel q a,delta,BitVec.add_comm]
        subst q
        simp [one,BitVec.truncate]
    · have neq : q≠a := by rintro rfl; simp at small
      have ne1 : q≠a+1#64 := by
        rintro rfl
        rw [BitVec.add_comm a,BitVec.add_sub_cancel] at small
        exact small (by decide)
      rw [ite_eq_right small,ite_eq_right ne1,ite_eq_right neq]

private theorem load_correct (h sg b : Bool) (m : Mem Meta) (a : BitVec 64) :
    loaded h sg b m.read8 a =
      (if sg && !b then m.readSized (size h) sg a else ((m.readSized (size h) sg a).truncate 32).zeroExtend 64) := by
  have signed {j : Nat} (x : BitVec j) : (x.signExtend 64).setWidth 32=x.signExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro q hq
    have h64 : q<64 := by omega
    simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_signExtend,hq,h64,decide_true,Bool.true_and]
  cases h <;> cases sg <;> cases b <;> simp [loaded,extend,size,Mem.readSized,Mem.read16,BitVec.truncate,signed] <;> bv_normalize

private theorem post_correct [VmMeta Meta] (h sg b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5)
    (s : CpuState O Meta) (hist : History) :
    let a := address h i (dm s) n
    post h sg b (offset h i) n d ⟨dm s,hist⟩=⟨dm (doneState h sg b s a d),event h sg b a::hist⟩ := by
  let a := address h i (dm s) n
  have addr : (dm s).regs n+offset h i=a := rfl
  have regs := FamilyMemory.update_read s d (loaded h sg b s.mem.read8 a)
  rw [load_correct] at regs
  unfold post
  simp only [addr]
  change (⟨⟨s.pc+4, if sg || b then updated (dm s).regs d (loaded h sg b s.mem.read8 a) else (dm s).regs,
    (dm s).vectors,(dm s).flags,if sg || b then s.mem.read8 else patch h a (zr (dm s) d) s.mem.read8⟩,
    event h sg b a::hist⟩ : State)=_
  rw [load_correct,patch_correct,← FamilyMemory.zr_read]
  cases sg <;> cases b <;> simp only [Bool.false_or,Bool.true_or,Bool.false_eq_true,↓reduceIte] at regs ⊢
  all_goals first | rfl | exact congrArg (fun r => (⟨⟨s.pc+4,r,(dm s).vectors,(dm s).flags,s.mem.read8⟩,
    event h _ _ a::hist⟩ : State)) regs.symm

theorem outcome_iff [VmMeta Meta] (h sg b : Bool) (R : State → State → Prop) (n : BitVec 5)
    (i : BitVec 12) (d : BitVec 5) (s : CpuState O Meta) (hist : History) (t : State) :
    let a := address h i (dm s) n
    interpret (outcome h sg b) R n i d ⟨dm s,hist⟩ t ↔ s.pc.toNat%4=0 ∧ (ready (dm s) n →
      t=⟨dm (doneState h sg b s a d),event h sg b a::hist⟩) := by
  rw [exact_wires,post_correct]
  apply and_congr Iff.rfl
  exact imp_congr_right fun _ => eq_comm

#print axioms outcome_iff
#print axioms guard_iff
end HOLBridge.Physical.Narrow
