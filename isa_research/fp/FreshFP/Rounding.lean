import FreshFP.Binary64

namespace FreshFP.Float64

/-- The integer chosen for the significand by the rounding operation. -/
def nearest (a b : Nat) : Nat :=
  let q := a/b
  let r := a%b
  q + (if 2*r > b || (2*r == b && q%2 == 1) then 1 else 0)

/-- The exact signed error, in units of the input denominator. -/
def errorUnits (a b : Nat) : Nat := Int.natAbs ((nearest a b * b : Nat) - (a : Int))

theorem nearest_half_and_even (a b : Nat) (hb : 0 < b) :
    2 * errorUnits a b ≤ b ∧ (2 * errorUnits a b = b → nearest a b % 2 = 0) := by
  let q := a/b
  let r := a%b
  have hr : r < b := Nat.mod_lt _ hb
  have hrq : r + q*b = a := by simpa [q,r,Nat.mul_comm] using Nat.mod_add_div a b
  have hn : nearest a b = q + (if 2*r > b ∨ 2*r = b ∧ q%2 = 1 then 1 else 0) := by
    simp [nearest,q,r]
  by_cases up : 2*r > b ∨ 2*r = b ∧ q%2 = 1
  · rw [if_pos up] at hn
    have he : errorUnits a b = b-r := by
      unfold errorUnits
      rw [hn,Nat.add_mul]
      have hx : (((q*b + 1*b : Nat) : Int)-a) = ((b-r : Nat):Int) := by omega
      rw [hx, Int.natAbs_natCast]
    rw [he,hn]
    omega
  · rw [if_neg up, Nat.add_zero] at hn
    have he : errorUnits a b = r := by
      unfold errorUnits
      rw [hn]
      have hx : (((q*b : Nat) : Int)-a) = -(r:Int) := by omega
      rw [hx, Int.natAbs_neg, Int.natAbs_natCast]
    rw [he,hn]
    omega

end FreshFP.Float64
