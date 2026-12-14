import OriginalClosure.VectorDecode
import Mathlib.Tactic.IntervalCases

namespace OriginalClosure.Vector
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def pack (f : Form) (d n m : BitVec 5) : BitVec 32 :=
  (if f=.add then 0x273#11 else 0x373#11) ++ m ++ (if f=.add then 53#6 else 55#6) ++ n ++ d

theorem base_mask (f : Form) (d n m : BitVec 5) :
    (pack f d n m).toNat &&& 0xbfa0fc00 = tag f := by
  have value : pack f d n m &&& 0xbfa0fc00#32=BitVec.ofNat 32 (tag f) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> cases f <;> unfold pack tag <;> bv_normalize
  cases f <;> exact congrArg BitVec.toNat value

theorem packed_fields (f : Form) (d n m : BitVec 5) :
    let w := pack f d n m
    getField f "Rd" w=some d.toNat ∧ getField f "Rn" w=some n.toNat ∧ getField f "Rm" w=some m.toNat ∧
    getField f "Q" w=some 1 ∧ getField f "sz" w=some 1 ∧
    getField f "U" w=some (if f=.add then 0 else 1) := by
  simp only [getField,layout_eq,fields]
  change some ((pack f d n m).extractLsb' 0 5).toNat = _ ∧ some ((pack f d n m).extractLsb' 5 5).toNat = _ ∧
    some ((pack f d n m).extractLsb' 16 5).toNat = _ ∧ some ((pack f d n m).extractLsb' 30 1).toNat = _ ∧
    some ((pack f d n m).extractLsb' 22 1).toNat = _ ∧ some ((pack f d n m).extractLsb' 29 1).toNat = _
  have rd : (pack f d n m).extractLsb' 0 5=d := by cases f <;> unfold pack <;> bv_normalize
  have rn : (pack f d n m).extractLsb' 5 5=n := by cases f <;> unfold pack <;> bv_normalize
  have rm : (pack f d n m).extractLsb' 16 5=m := by cases f <;> unfold pack <;> bv_normalize
  have q : (pack f d n m).extractLsb' 30 1=1#1 := by cases f <;> unfold pack <;> bv_normalize
  have sz : (pack f d n m).extractLsb' 22 1=1#1 := by cases f <;> unfold pack <;> bv_normalize
  have u : (pack f d n m).extractLsb' 29 1=(if f=.add then 0#1 else 1#1) := by cases f <;> unfold pack <;> bv_normalize
  rw [rd,rn,rm,q,sz,u]
  cases f <;> simp

theorem resolves (f : Form) (d n m : BitVec 5) : resolve f (pack f d n m)=some (d.toNat,n.toNat,m.toNat,2) := by
  obtain ⟨rd,rn,rm,q,sz,u⟩ := packed_fields f d n m
  cases f <;> simp [resolve,layout_eq,shape_parsed,body_parsed,base_mask,formats,rd,rn,rm,q,sz,u]

def physical (f : Form) (w : BitVec 32) : Bool :=
  w &&& 0xffe0fc00#32 == (if f=.add then 0x4e60d400#32 else 0x6e60dc00#32)

private theorem fieldBit (w : BitVec 32) (base len i : Nat) (h : i<len) :
    (w.extractLsb' base len).extractLsb' i 1=w.extractLsb' (base+i) 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain rfl : j=0 := by omega
  simp only [BitVec.getLsbD_extractLsb',Nat.zero_lt_succ,decide_true,Bool.true_and,Nat.add_zero,h]

theorem physical_image (f : Form) (w : BitVec 32) : physical f w ↔ ∃ d n m, w=pack f d n m := by
  constructor
  · intro h
    refine ⟨w.extractLsb' 0 5,w.extractLsb' 5 5,w.extractLsb' 16 5,?_⟩
    unfold physical at h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have equal := congrArg (fun x : BitVec 32 => x.getLsbD i) (beq_iff_eq.mp h)
    cases f <;> interval_cases i <;> unfold pack <;> bv_normalize <;>
      simp_all [beq_iff_eq] <;> simp (disch := decide) [fieldBit] at *
  · rintro ⟨d,n,m,rfl⟩
    unfold physical
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases f <;> interval_cases i <;> unfold pack <;> bv_normalize

end OriginalClosure.Vector
