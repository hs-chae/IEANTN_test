import OriginalClosure.FPControlDecode
import Mathlib.Tactic.IntervalCases

namespace OriginalClosure.FPControl

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def regWord (n m : BitVec 5) : BitVec 32 := 0x0f3#11 ++ m ++ 8#6 ++ n ++ 16#5
def zeroWord (n : BitVec 5) : BitVec 32 := 0x0f3#11 ++ 0#5 ++ 8#6 ++ n ++ 24#5
def selWord (d n m : BitVec 5) (c : BitVec 4) : BitVec 32 :=
  0x0f3#11 ++ m ++ c ++ 3#2 ++ n ++ d

private theorem slice_one (w : BitVec 32) (base len i : Nat) (h : i<len) :
    (w.extractLsb' base len).extractLsb' i 1=w.extractLsb' (base+i) 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have z : j=0 := by omega
  subst j
  simp only [BitVec.getLsbD_extractLsb',Nat.zero_lt_succ,decide_true,Bool.true_and,Nat.add_zero,h]

theorem reg_image (w : BitVec 32) : accepts .compareRegs w ↔ ∃ n m, w=regWord n m := by
  simp only [accepts,layout_eq,code]
  constructor
  · intro h
    refine ⟨w.extractLsb' 5 5,w.extractLsb' 16 5,?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have equal := congrArg (fun u : BitVec 32 => u.getLsbD i) (beq_iff_eq.mp h)
    interval_cases i <;> unfold regWord <;> bv_normalize <;> simp_all [beq_iff_eq] <;> simp (disch := decide) [slice_one] at *
  · rintro ⟨n,m,rfl⟩
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> unfold regWord <;> bv_normalize

theorem zero_image (w : BitVec 32) : accepts .compareZero w ↔ ∃ n, w=zeroWord n := by
  simp only [accepts,layout_eq,code]
  constructor
  · intro h
    refine ⟨w.extractLsb' 5 5,?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have equal := congrArg (fun u : BitVec 32 => u.getLsbD i) (beq_iff_eq.mp h)
    interval_cases i <;> unfold zeroWord <;> bv_normalize <;> simp_all [beq_iff_eq] <;> simp (disch := decide) [slice_one] at *
  · rintro ⟨n,rfl⟩
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> unfold zeroWord <;> bv_normalize

theorem select_image (w : BitVec 32) : accepts .select w ↔ ∃ d n m c, w=selWord d n m c := by
  simp only [accepts,layout_eq,code]
  constructor
  · intro h
    refine ⟨w.extractLsb' 0 5,w.extractLsb' 5 5,w.extractLsb' 16 5,w.extractLsb' 12 4,?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have equal := congrArg (fun u : BitVec 32 => u.getLsbD i) (beq_iff_eq.mp h)
    interval_cases i <;> unfold selWord <;> bv_normalize <;> simp_all [beq_iff_eq] <;> simp (disch := decide) [slice_one] at *
  · rintro ⟨d,n,m,c,rfl⟩
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> unfold selWord <;> bv_normalize

/-- Field lookup uses the names and spans of the checked XML diagram. -/
theorem reg_operands (n m : BitVec 5) :
    bits .compareRegs "Rn" (regWord n m)=some n.toNat ∧
    bits .compareRegs "Rm" (regWord n m)=some m.toNat ∧
    bits .compareRegs "opc" (regWord n m)=some 2 := by
  simp only [bits,layout_eq,fields]
  change some ((regWord n m).extractLsb' 5 5).toNat = _ ∧
    some ((regWord n m).extractLsb' 16 5).toNat = _ ∧
    some ((regWord n m).extractLsb' 3 2).toNat = _
  have a : (regWord n m).extractLsb' 5 5=n := by unfold regWord; bv_normalize
  have b : (regWord n m).extractLsb' 16 5=m := by unfold regWord; bv_normalize
  have c : (regWord n m).extractLsb' 3 2=2#2 := by unfold regWord; bv_normalize
  rw [a,b,c]
  decide +revert

theorem zero_operands (n : BitVec 5) :
    bits .compareZero "Rn" (zeroWord n)=some n.toNat ∧
    bits .compareZero "Rm" (zeroWord n)=some 0 ∧
    bits .compareZero "opc" (zeroWord n)=some 3 := by
  simp only [bits,layout_eq,fields]
  change some ((zeroWord n).extractLsb' 5 5).toNat = _ ∧
    some ((zeroWord n).extractLsb' 16 5).toNat = _ ∧
    some ((zeroWord n).extractLsb' 3 2).toNat = _
  have a : (zeroWord n).extractLsb' 5 5=n := by unfold zeroWord; bv_normalize
  have b : (zeroWord n).extractLsb' 16 5=0#5 := by unfold zeroWord; bv_normalize
  have c : (zeroWord n).extractLsb' 3 2=3#2 := by unfold zeroWord; bv_normalize
  rw [a,b,c]
  simp

theorem select_operands (d n m : BitVec 5) (c : BitVec 4) :
    bits .select "Rd" (selWord d n m c)=some d.toNat ∧
    bits .select "Rn" (selWord d n m c)=some n.toNat ∧
    bits .select "Rm" (selWord d n m c)=some m.toNat ∧
    bits .select "cond" (selWord d n m c)=some c.toNat := by
  simp only [bits,layout_eq,fields]
  change some ((selWord d n m c).extractLsb' 0 5).toNat = _ ∧
    some ((selWord d n m c).extractLsb' 5 5).toNat = _ ∧
    some ((selWord d n m c).extractLsb' 16 5).toNat = _ ∧
    some ((selWord d n m c).extractLsb' 12 4).toNat = _
  have a : (selWord d n m c).extractLsb' 0 5=d := by unfold selWord; bv_normalize
  have b : (selWord d n m c).extractLsb' 5 5=n := by unfold selWord; bv_normalize
  have e : (selWord d n m c).extractLsb' 16 5=m := by unfold selWord; bv_normalize
  have f : (selWord d n m c).extractLsb' 12 4=c := by unfold selWord; bv_normalize
  simp [a,b,e,f]

end OriginalClosure.FPControl
