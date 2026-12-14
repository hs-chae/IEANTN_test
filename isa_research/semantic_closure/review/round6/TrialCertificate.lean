import LCMClosure.DivisionCover

namespace RoundSix
open FreshA64 FreshA64.Application

theorem rem_nat (n d : Word) (pos : 0 < d.toNat) :
    (remainder n d).toNat = n.toNat % d.toNat := by
  have nz : d ≠ 0 := fun e => by subst d; exact Nat.lt_irrefl 0 pos
  have small := n.toNat_lt
  have bound := Nat.div_mul_le_self n.toNat d.toNat
  have parts := Nat.mod_add_div n.toNat d.toNat
  rw [Nat.mul_comm d.toNat (n.toNat/d.toNat)] at parts
  simp only [remainder,quotient,beq_iff_eq,ite_eq_right nz,UInt64.toNat_sub,
    UInt64.toNat_mul,UInt64.toNat_div,Nat.mod_eq_of_lt (lt_of_le_of_lt bound small)]
  omega

theorem again_of_square (n d : Word) (hs : (d.toNat+1)*(d.toNat+1) ≤ n.toNat) :
    again n d = true := by
  have small := n.toNat_lt
  have old : d.toNat + 1 < 2^64 := by nlinarith
  have add : (d+1).toNat=d.toNat+1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt old
  have nz : d+1 ≠ 0 := fun e => by rw [e] at add; simp at add
  have div := (Nat.le_div_iff_mul_le (Nat.succ_pos d.toNat)).mpr hs
  have le : d+1 ≤ quotient n (d+1) := by
    rw [UInt64.le_iff_toNat_le,quotient,ite_eq_right (by simpa using nz),UInt64.toNat_div,add]
    exact div
  change (Bool.not ((decide (quotient n (d+1) ≤ d+1)) && Bool.not ((d+1-quotient n (d+1)) == 0))) = true
  by_cases eq : d+1=quotient n (d+1)
  · rw [←eq]; simp
  · have nzle : ¬ quotient n (d+1) ≤ d+1 := by
      intro back
      apply eq
      exact UInt64.toNat_inj.mp (Nat.le_antisymm le back)
    simp [nzle]

theorem tested_nonfactor {k : Nat} {n d : Word}
    (ok : trial k n d = some true) {j : Nat} (start : 0 < d.toNat)
    (lo : d.toNat ≤ j) (hi : j*j ≤ n.toNat) : n.toNat%j ≠ 0 := by
  induction k generalizing d with
  | zero => contradiction
  | succ k ih =>
    by_cases bad : remainder n d == 0
    · simp [trial,bad] at ok
    · by_cases same : d.toNat=j
      · rw [←same,←rem_nat n d start]
        intro zero
        exact bad (beq_iff_eq.mpr (UInt64.toNat_inj.mp zero))
      · have hsq : (d.toNat+1)*(d.toNat+1) ≤ n.toNat :=
          (Nat.mul_self_le_mul_self (by omega : d.toNat+1≤j)).trans hi
        have again := again_of_square n d hsq
        simp only [trial,bad,again,ite_true] at ok
        have small := n.toNat_lt
        have h : (d+1).toNat=d.toNat+1 := by
          rw [UInt64.toNat_add]; apply Nat.mod_eq_of_lt; change d.toNat+1<2^64
          nlinarith
        exact ih ok (h ▸ Nat.succ_pos _) (by omega)

theorem accepted_prime (n : Word) (size : 2 ≤ n.toNat) {k : Nat}
    (ok : trial k n 2 = some true) : Nat.Prime n.toNat := by
  refine Nat.prime_def_le_sqrt.mpr ⟨size,?_⟩
  intro j two hs dv
  exact tested_nonfactor ok (by decide) two (Nat.le_sqrt.mp hs) (Nat.mod_eq_zero_of_dvd dv)

end RoundSix
