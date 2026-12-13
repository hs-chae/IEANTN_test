import SemanticFP.Round

namespace SemanticFP
open Arm FreshFP.Float64

def DyadValue (a : Dyad) : Value := ⟨a.negative, (a.sig:ℚ)*pow2 a.exp⟩

theorem unpack_eq_reference (w : UInt64) :
    (unpack w).map DyadValue = unpack64 w := by
  let n := w.toNat
  let e := n / 2^52 % 2048
  let f := n % 2^52
  have sign : (n / 2^63 != 0) = decide (2^63 ≤ n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,decide_eq_true_eq]
    omega
  change (if e == 2047 then none else if e == 0 then
    if f == 0 then some ⟨n / 2^63 != 0, 0, 0⟩ else none
    else some ⟨n / 2^63 != 0, 2^52+f, (e:ℤ)-1075⟩).map DyadValue =
    if e = 0 then (if f = 0 then some ⟨decide (2^63 ≤ n),0⟩ else none)
    else if e = 2047 then none
    else some ⟨decide (2^63 ≤ n),pow2 ((e:ℤ)-1023)*(1+(f:ℚ)/2^52)⟩
  by_cases h : e = 2047
  · simp [h]
  by_cases z : e = 0
  · by_cases g : f = 0 <;> simp [z,g,DyadValue] <;> exact sign
  simp only [beq_iff_eq,h,z,ite_false,Option.map_some,DyadValue,sign,Option.some.injEq]
  congr 1
  have he : (e:ℤ)-1075 = (e:ℤ)-1023-52 := by omega
  rw [he]; unfold pow2; rw [zpow_sub₀ (by decide)]
  norm_num; ring

def translate : BinOp → Operator
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div

private theorem signedShift (neg : Bool) (s : ℕ) (i e : ℤ) (h : e ≤ i) :
    ((if neg then -((s <<< (i-e).toNat : ℕ):ℤ) else ((s <<< (i-e).toNat : ℕ):ℤ)) : ℚ)
      *pow2 e = signed neg ((s:ℚ)*pow2 i) := by
  have hi : ((i-e).toNat:ℤ) + e = i := by omega
  have ref : (2:ℚ)^(i-e).toNat * pow2 e = pow2 i := by
    calc
      _ = pow2 (((i-e).toNat:ℤ)+e) := by simp only [pow2,zpow_add₀ (by decide : (2:ℚ) ≠ 0),zpow_natCast]
      _ = _ := congrArg pow2 hi
  cases neg <;> simp [signed,Nat.shiftLeft_eq,mul_assoc,ref]

private theorem add_sub_round (a b : Dyad) (sub : Bool) :
    let bs := b.negative != sub
    let e := min a.exp b.exp
    let ax := a.sig <<< (a.exp-e).toNat
    let bx := b.sig <<< (b.exp-e).toNat
    let z : ℤ := (if a.negative then -(ax:ℤ) else (ax:ℤ)) +
      (if bs then -(bx:ℤ) else (bx:ℤ))
    let neg := if z == 0 then a.negative && bs else decide (z < 0)
    round neg z.natAbs 1 e =
      let v := (DyadValue a).real + signed bs (DyadValue b).magnitude
      round64 (if v=0 then a.negative && bs else decide (v < 0)) |v| := by
  intro bs e ax bx z neg
  let v := (DyadValue a).real + signed bs (DyadValue b).magnitude
  have hp : 0 < pow2 e := by unfold pow2; positivity
  have hz : (z:ℚ)*pow2 e = v := by
    dsimp only [z,v,Value.real,DyadValue]
    rw [Int.cast_add,add_mul]
    have aeq := signedShift a.negative a.sig a.exp e (min_le_left _ _)
    have beq := signedShift bs b.sig b.exp e (min_le_right _ _)
    split_ifs at aeq beq ⊢ <;> simp_all only [Int.cast_neg,Int.cast_natCast]
    all_goals exact congrArg₂ (·+·) aeq beq
  have ze : z = 0 ↔ v = 0 := by rw [←hz,mul_eq_zero]; simp [hp.ne']
  have zl : z < 0 ↔ v < 0 := by rw [←hz,show (0:ℚ) = 0 * pow2 e by simp, mul_lt_mul_iff_left₀ hp]; exact_mod_cast Iff.rfl
  have na : (z.natAbs:ℚ) * pow2 e = |v| := by
    rw [← hz,abs_mul,abs_of_pos hp, Nat.cast_natAbs, Int.cast_abs]
  rw [round_eq_reference _ _ _ _ (by decide)]
  simp only [Nat.cast_one,div_one,na,neg,beq_iff_eq,ze,zl]
  rfl

theorem operate_eq_reference (op : BinOp) (x y : UInt64) :
    operate op x y = binary64 (translate op) x y := by
  unfold binary64 operate
  rw [←unpack_eq_reference,←unpack_eq_reference]
  cases hx : unpack x with
  | none => simp
  | some a =>
    cases hy : unpack y with
    | none => simp
    | some b =>
      cases op with
      | add => exact add_sub_round a b false
      | sub => exact add_sub_round a b true
      | mul =>
        change FreshFP.Float64.round _ (a.sig*b.sig) 1 (a.exp+b.exp) = calculate .mul _ _
        simp [translate,calculate,DyadValue,round_eq_reference _ _ _ _ (by decide : 1 ≠ 0),
          pow2,zpow_add₀ (by decide : (2:ℚ) ≠ 0),Bool.xor]
        ring_nf
      | div =>
        change FreshFP.Float64.round _ a.sig b.sig (a.exp-b.exp) = calculate .div _ _
        by_cases hb : b.sig = 0
        · simp [translate,calculate,DyadValue,hb,FreshFP.Float64.round]
        · have pn : pow2 b.exp ≠ 0 := by unfold pow2; positivity
          have pn2 : (2:ℚ)^b.exp ≠ 0 := pn
          simp [translate,calculate,DyadValue,hb,pn2, round_eq_reference _ _ _ _ hb,
            pow2,zpow_sub₀ (by decide : (2:ℚ) ≠ 0),Bool.xor]
          ring_nf

end SemanticFP
