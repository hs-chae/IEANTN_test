import FamilyAction
import ProofLib.BV.Flags

namespace HOLBridge.Conditional
open Arm64 AtomSep HOLBridge.StatePorts

def test (cc f : BitVec 4) : Bool :=
  let n := f.getLsbD 3
  let z := f.getLsbD 2
  let c := f.getLsbD 1
  let v := f.getLsbD 0
  match cc.toNat with
  | 0 => z | 1 => !z | 2 => c | 3 => !c | 4 => n | 5 => !n | 6 => v | 7 => !v
  | 8 => c && !z | 9 => !(c && !z) | 10 => n==v | 11 => !(n==v)
  | 12 => !z && (n==v) | 13 => !(!z && (n==v)) | _ => true

theorem test_iff (cc : BitVec 4) (ps : PState) : ConditionHolds (CondCode.ofBits cc) ps = test cc (flagBits ps) := by
  have table : ∀ c f : BitVec 4, ConditionHolds (CondCode.ofBits c) (PState.ofBits4 f)=test c f := by
    decide +kernel
  have h := table cc (flagBits ps)
  rw [pstate_roundtrip] at h
  exact h

def cmp (sub : Bool) (x y : BitVec n) : PState :=
  let d := if sub then x-y else x+y
  ⟨decide (d.toInt<0),decide (d.toNat=0),
    (if sub then decide ((x.toNat:Int)-y.toNat=d.toNat) else decide (x.toNat+y.toNat≠d.toNat)),
    (if sub then decide (x.toInt-y.toInt≠d.toInt) else decide (x.toInt+y.toInt≠d.toInt))⟩

private def wideSigned (x y : BitVec n) (b : Bool) : BitVec (n+1) :=
  (if b then 1 else 0) + (y.signExtend (n+1) + x.signExtend (n+1))

private theorem wide_exact (x y : BitVec (n+1)) (b : Bool) :
    (wideSigned x y b).toInt=x.toInt+y.toInt+b.toNat := by
  have cin : (if b then (1 : BitVec (n+1+1)) else 0)=BitVec.ofInt _ (b.toNat:Int) := by
    cases b <;> simp
  unfold wideSigned
  rw [cin,BitVec.signExtend,BitVec.signExtend,← BitVec.ofInt_add,← BitVec.ofInt_add]
  have lx := BitVec.le_toInt x
  have ly := BitVec.le_toInt y
  have ux := BitVec.toInt_lt (x := x)
  have uy := BitVec.toInt_lt (x := y)
  have cb : (b.toNat:Int)≤1 := by cases b <;> decide
  simp only [Nat.add_sub_cancel] at lx ly ux uy
  rw [BitVec.toInt_ofInt_eq_self (by omega) (by simp only [Nat.add_sub_cancel,Int.pow_succ]; omega)
    (by simp only [Nat.add_sub_cancel,Int.pow_succ]; omega)]
  omega

private theorem discarded (v : BitVec (n+1)) (_pos : 0<n) :
    decide ((v.truncate n).toInt≠v.toInt) = (v.msb != (v.truncate n).msb) := by
  rw [← BitVec.toInt_signExtend_of_le (x := v.truncate n) (v := n+1) (by omega)]
  simp only [ne_eq,BitVec.toInt_inj]
  have eq : (v.truncate n).signExtend (n+1)=v ↔ v.msb=(v.truncate n).msb := by
    constructor
    · intro h
      have bit := congrArg BitVec.msb h
      simpa [BitVec.msb_signExtend,show ¬n+1≤n by omega] using bit.symm
    · intro h
      ext i hi
      rw [BitVec.getElem_signExtend]
      by_cases inside : i<n
      · simp [inside,BitVec.truncate_eq_setWidth,BitVec.getElem_setWidth,BitVec.getLsbD_eq_getElem hi]
      · have ix : i=n := by omega
        subst i
        simpa [BitVec.msb_eq_getLsbD_last,BitVec.getLsbD_eq_getElem] using h.symm
  simp only [eq]
  cases v.msb <;> cases (v.truncate n).msb <;> rfl

private theorem wide_low (x y : BitVec n) (b : Bool) : (wideSigned x y b).truncate n=adcVal x y b := by
  have lo (v : BitVec n) : (v.signExtend (n+1)).setWidth n=v := by
    ext i hi
    simp [BitVec.getElem_setWidth,hi,BitVec.getElem_signExtend,show i<n+1 by omega]
  unfold wideSigned adcVal AddWithCarry
  dsimp only
  simp only [BitVec.truncate_eq_setWidth,BitVec.setWidth_add _ _ (by omega : n≤n+1),lo]
  simp [BitVec.setWidth_setWidth_of_le _ (by omega : n≤n+1)]

theorem overflow (x y : BitVec (n+1)) (b : Bool) :
    (adcPState x y b).v = decide (x.toInt+y.toInt+b.toNat≠(adcVal x y b).toInt) := by
  have proof := discarded (wideSigned x y b) (by omega)
  rw [wide_exact,wide_low] at proof
  change ((wideSigned x y b).msb != (adcVal x y b).msb) = _
  rw [← proof]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ne_comm

private theorem compl (x : BitVec (n+1)) : (~~~x).toInt = -x.toInt - 1 := by
  rw [BitVec.toInt_eq_msb_cond,BitVec.toInt_eq_msb_cond x,BitVec.toNat_not,BitVec.msb_not]
  have lim := x.isLt
  have bound : 0<(2:Nat)^(n+1) := Nat.two_pow_pos _
  cases x.msb <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
  all_goals simp only [show 0<n+1 by omega,decide_true,Bool.true_and,Bool.false_eq_true,↓reduceIte]
  all_goals rw [Int.natCast_sub (by omega : x.toNat≤2^(n+1)-1),Int.natCast_sub (by omega : 1≤2^(n+1))]
  all_goals simp only [Int.natCast_one,Int.natCast_pow]; omega

private theorem ps_ext (p q : PState) (hn : p.n=q.n) (hz : p.z=q.z) (hc : p.c=q.c) (hv : p.v=q.v) : p=q := by
  cases p; cases q; simp_all

private theorem carry_law (a b d size : Nat) (hc : Bool) (pos : 0<size)
    (eq : d+size*hc.toNat=a+b) : hc=decide (a+b≠d) := by
  cases hc <;> simp_all <;> omega

private theorem borrow_law (a b d size : Nat) (hc : Bool) (pos : 0<size)
    (eq : d+b=a+size*(if hc then 0 else 1)) : hc=decide ((a:Int)-b=d) := by
  cases hc <;> simp_all <;> omega

theorem source_flags (x y : BitVec (n+1)) (sub : Bool) :
    (if sub then subPState x y else addPState x y)=cmp sub x y := by
  have sign (a : BitVec (n+1)) : a.msb=decide (a.toInt<0) := BitVec.msb_eq_toInt
  have zero (a : BitVec (n+1)) : (a==0)=decide (a.toNat=0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    exact ⟨fun e => e ▸ rfl,fun e=> BitVec.eq_of_toNat_eq e⟩
  cases sub
  · have res := AddWithCarry_add_fst x y
    have neg : (addPState x y).n=(x+y).msb := congrArg BitVec.msb res
    have z : (addPState x y).z=((x+y)==0) := congrArg (·==0) res
    have v := overflow x y false
    change _ = decide (x.toInt+y.toInt+false.toNat≠(AddWithCarry x y false).1.toInt) at v
    rw [res] at v
    have c := add_toNat_carry x y
    have pos := Nat.two_pow_pos (n+1)
    have carry : (addPState x y).c=decide (x.toNat+y.toNat≠(x+y).toNat) :=
      carry_law _ _ _ _ _ pos c
    have vv : (addPState x y).v=decide (x.toInt+y.toInt≠(x+y).toInt) := by
      simpa only [Bool.toNat_false,Int.natCast_zero,Int.add_zero,adcPState,addPState] using v
    exact ps_ext _ _ (neg.trans (sign _)) (z.trans (zero _)) carry vv
  · have res := AddWithCarry_sub_fst x y
    have neg : (subPState x y).n=(x-y).msb := congrArg BitVec.msb res
    have z : (subPState x y).z=((x-y)==0) := congrArg (·==0) res
    have v := overflow x (~~~y) true
    change _ = decide (x.toInt+(~~~y).toInt+true.toNat≠(AddWithCarry x (~~~y) true).1.toInt) at v
    rw [res,compl,show x.toInt+(-y.toInt-1)+true.toNat=x.toInt-y.toInt by simp; omega] at v
    have c := sub_toNat_borrow x y
    have pos := Nat.two_pow_pos (n+1)
    have carry : (subPState x y).c=decide ((x.toNat:Int)-y.toNat=(x-y).toNat) :=
      borrow_law _ _ _ _ _ pos c
    exact ps_ext _ _ (neg.trans (sign _)) (z.trans (zero _)) carry v

#print axioms test_iff
#print axioms source_flags
end HOLBridge.Conditional
