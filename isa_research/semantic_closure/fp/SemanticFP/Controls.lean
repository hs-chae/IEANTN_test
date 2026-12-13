import SemanticFP.Normalize
import FreshFP.Strict

namespace SemanticFP.Arm
open FreshFP

/-- 2019 VFPExpandImm with E=11 and F=52. Sign:one complemented bit:eight
copies:two exponent bits:four fraction bits:48 zeroes. -/
def expandImm (imm : Fin 256) : UInt64 :=
  let b := imm.val.testBit 6
  let sign := if imm.val.testBit 7 then 1 else 0
  let exp := (if b then 0 else 1024) + (if b then 255*4 else 0) + imm.val/16%4
  ((sign*2^63 + exp*2^52 + imm.val%16*2^48):ℕ).toUInt64

theorem imm8_all : ∀ i : Fin 256, Strict.expandImm i.val = expandImm i := by decide +kernel

/-- The 2019 ConditionHolds case tree on the four NZCV bits. -/
def condHolds (c f : ℕ) : Bool :=
  let z := f.testBit 2
  let n := f.testBit 3
  let carry := f.testBit 1
  let v := f.testBit 0
  let base := match c/2%8 with
    | 0 => z | 1 => carry | 2 => n | 3 => v | 4 => carry && !z
    | 5 => n == v | 6 => n == v && !z | _ => true
  if c.testBit 0 && c%16 != 15 then !base else base

private theorem mask (f k : ℕ) :
    (f &&& 2^k != 0) = f.testBit k := by
  have h : f &&& 2^k = if f.testBit k then 2^k else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases eq : k = i
    · subst i
      cases hx : f.testBit k <;> simp [Nat.testBit_two_pow,hx]
    · cases hx : f.testBit k <;> simp [Nat.testBit_two_pow,hx,eq]
  rw [h]
  cases hx : f.testBit k <;> simp

theorem cond_mi (flags : ℕ) : Strict.hasCond 4 flags = some (condHolds 4 flags) := by
  change some (flags &&& 2^3 != 0) = some (flags.testBit 3)
  rw [mask]

theorem cond_ls (flags : ℕ) : Strict.hasCond 9 flags = some (condHolds 9 flags) := by
  have z := mask flags 2
  have c := mask flags 1
  change some ((flags &&& 2^1 == 0) || (flags &&& 2^2 != 0)) =
    some (!(flags.testBit 1 && !(flags.testBit 2)))
  rw [← z,← c]
  change some ((_ == 0) || (flags &&& 2^2 != 0)) =
    some (!((!(flags &&& 2^1 == 0)) && !(flags &&& 2^2 != 0)))
  cases (flags &&& 2^1 == 0) <;> cases (flags &&& 2^2 != 0) <;> rfl

theorem cond_of_success (c flags : ℕ) (value : Bool) (h : Strict.hasCond c flags = some value) :
    (c = 4 ∨ c = 9) ∧ condHolds c flags = value := by
  by_cases a : c=4
  · subst c; rw [cond_mi] at h; exact ⟨Or.inl rfl,Option.some.inj h⟩
  by_cases b : c=9
  · subst c; rw [cond_ls] at h; exact ⟨Or.inr rfl,Option.some.inj h⟩
  simp [Strict.hasCond,a,b] at h

/-- Raw AArch64 FPCR controls which influence the selected arithmetic. -/
structure Controls where
  rmode : ℕ
  flush : Bool
  defaultNaN : Bool
  iocTrap : Bool
  dzcTrap : Bool
  ofcTrap : Bool
  ufcTrap : Bool
  ixcTrap : Bool
  idcTrap : Bool
  deriving DecidableEq

def controls (fpcr : UInt32) : Controls :=
  let f := fpcr.toNat
  ⟨f/2^22%4,f.testBit 24,f.testBit 25,f.testBit 8,f.testBit 9,
    f.testBit 10,f.testBit 11,f.testBit 12,f.testBit 15⟩

theorem default_controls : controls 0 = ⟨0,false,false,false,false,false,false,false,false⟩ :=
  by decide +kernel

theorem ix_disabled_sticky (fpsr : ℕ) (ix : Bool) (j : ℕ) :
    (updateFPSR fpsr ix).testBit j =
      (fpsr.testBit j || (ix && decide (j=4))) := by
  cases ix with
  | false => simp [updateFPSR]
  | true =>
    change (fpsr ||| 2^4).testBit j = _
    rw [Nat.testBit_or,Nat.testBit_two_pow]
    simp [eq_comm]

end SemanticFP.Arm
