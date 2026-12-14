import MultiplyDecode
import ProofLib.BV.Norm

namespace HOLBridge.Multiply
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind

def integerTypes : String → Type
  | "A" => Int
  | _ => Prop

def integerGraph (e : Int) (v : BitVec n) : Prop :=
  frame.eval (Env.nil (φ := integerTypes)) (v.toNat : Int) (e % ((2^n : Nat):Int)) True True

theorem integerGraph_iff (e : Int) (v : BitVec n) : integerGraph e v ↔ v=BitVec.ofInt n e := by
  refine (Logic.frame_iff integerTypes (v.toNat : Int) (e % ((2^n : Nat):Int)) True True).trans ?_
  have nonneg : 0≤e % ((2^n : Nat):Int) := Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos n)))
  constructor
  · rintro ⟨h,_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    exact congrArg Int.toNat h
  · rintro rfl
    exact ⟨(congrArg (fun z : Nat => (z:Int)) (BitVec.toNat_ofInt e)).trans (Int.toNat_of_nonneg nonneg),rfl⟩

def accExpr (sub : Bool) (x y a : BitVec n) : Int :=
  if sub then a.toInt-x.toInt*y.toInt else a.toInt+x.toInt*y.toInt

theorem acc_value (sub : Bool) (x y a : BitVec n) : BitVec.ofInt n (accExpr sub x y a)=
    if sub then a-x*y else a+x*y := by
  cases sub <;> simp only [accExpr,↓reduceIte,Bool.false_eq_true,Int.sub_eq_add_neg,
    BitVec.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.ofInt_mul,BitVec.ofInt_toInt]

def highExpr (sg : Bool) (x y : BitVec 64) : Int :=
  if sg then x.toInt*y.toInt/2^64 else ((x.toNat*y.toNat/2^64:Nat):Int)

theorem high_signed_word (q : Int) :
    (((BitVec.ofInt 128 q >>> 64).setWidth 64):BitVec 64)=BitVec.ofInt 64 (q/2^64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofInt]
  omega

theorem high_signed (x y : BitVec 64) : BitVec.ofInt 64 (highExpr true x y)=
    ((x.signExtend 128 * y.signExtend 128) >>> 64).truncate 64 := by
  simp only [highExpr,↓reduceIte,← high_signed_word,BitVec.ofInt_mul,BitVec.signExtend]

theorem high_unsigned (x y : BitVec 64) :
    (((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64).toNat=x.toNat*y.toNat/2^64 :=
  AtomSep.BV.toNat_umulh_of_le x y (by decide)

theorem high_unsigned_word (x y : BitVec 64) : BitVec.ofInt 64 (highExpr false x y)=
    ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64 := by
  apply BitVec.eq_of_toNat_eq
  have eq := high_unsigned x y
  have h := (((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64).isLt
  rw [eq] at h ⊢
  simp only [highExpr,Bool.false_eq_true,↓reduceIte,BitVec.ofInt_natCast,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

def longExpr (sub : Bool) (x y : BitVec 32) (a : BitVec 64) : Int :=
  if sub then (a.toNat:Int)-(x.toNat:Int)*(y.toNat:Int) else ((a.toNat+x.toNat*y.toNat:Nat):Int)

private theorem extend (x : BitVec 32) : BitVec.ofInt 64 (x.toNat:Int)=x.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ofInt_natCast,BitVec.toNat_ofNat,BitVec.zeroExtend,BitVec.toNat_setWidth]

theorem long_value (sub : Bool) (x y : BitVec 32) (a : BitVec 64) : BitVec.ofInt 64 (longExpr sub x y a)=
    if sub then a-x.zeroExtend 64*y.zeroExtend 64 else a+x.zeroExtend 64*y.zeroExtend 64 := by
  have same : BitVec.ofInt 64 (a.toNat:Int)=a := by simp
  cases sub <;> simp only [longExpr,↓reduceIte,Bool.false_eq_true,Int.sub_eq_add_neg,Int.natCast_add,Int.natCast_mul,
    BitVec.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.ofInt_mul,same,extend]

theorem unsigned_low (x y a : BitVec n) : (BitVec.ofInt n (accExpr false x y a)).toNat=
    (a.toNat+x.toNat*y.toNat)%2^n := by
  rw [acc_value]
  simp [BitVec.toNat_add,BitVec.toNat_mul]

theorem unsigned_sub (x y a : BitVec n) : BitVec.ofInt n (accExpr true x y a)=
    BitVec.ofInt n ((a.toNat:Int)-(x.toNat:Int)*(y.toNat:Int)) := by
  rw [acc_value]
  simp [Int.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.ofInt_mul]

#print axioms integerGraph_iff
#print axioms acc_value
#print axioms high_signed
#print axioms high_unsigned
#print axioms long_value
end HOLBridge.Multiply
