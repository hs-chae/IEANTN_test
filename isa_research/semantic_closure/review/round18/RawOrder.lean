import RawCompatible

namespace RawAdd
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource ExactTiny
set_option maxRecDepth 65536

def quieted (w : UInt64) := (w.toNat ||| (1 <<< 51)).toUInt64

theorem signaling_bit {w : UInt64} (h : (unpack w false).cls=.snan) : w.toNat.testBit 51=false := by
  by_cases e : expField w=0
  · simp only [cases64,e,ite_true] at h; split at h <;> contradiction
  by_cases top : expField w=2047
  · by_cases z : fracField w=0
    · simp [cases64,e,top,z] at h
    · have f : (fracField w).testBit 51=false := by
        cases q : (fracField w).testBit 51 <;> simp_all [cases64]
      simp only [fracField,Nat.testBit_mod_two_pow,show decide (51<52)=true from rfl,Bool.true_and] at f
      exact f
  · simp [cases64,e,top] at h

theorem quiet_injective {x y : UInt64} (a : (unpack x false).cls=.snan) (b : (unpack y false).cls=.snan) :
    quieted x=quieted y ↔ x=y := by
  constructor
  · intro eq
    have enc (w : UInt64) : (quieted w).toNat=w.toNat ||| 2^51 := by
      change (UInt64.ofNat (w.toNat ||| 2^51)).toNat=_
      rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (Nat.or_lt_two_pow w.toNat_lt_size (by decide))]
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases pos : i=51
    · subst i; rw [signaling_bit a,signaling_bit b]
    · have bits := congrArg (fun w : UInt64 => w.toNat.testBit i) eq
      change (quieted x).toNat.testBit i=(quieted y).toNat.testBit i at bits
      simpa only [enc,Nat.testBit_or,Nat.testBit_two_pow,Ne.symm pos,decide_false,Bool.or_false] using bits
  · rintro rfl; rfl

theorem special_swap (a b : Outcome) (fpsr : Nat) : specialWord a b fpsr=specialWord b a fpsr := by
  cases a with | mk ca sa va ea fa da =>
    cases b with | mk cb sb vb eb fb db =>
      cases ca <;> cases cb <;> cases sa <;> cases sb <;> rfl

/-- All ordered raw pairs, comparing both output payload and full FPSR. Swap
    sensitivity occurs exactly for different NaN words in the same priority class. -/
theorem swap_iff (x y : UInt64) (fpsr : Nat) :
    lane x y fpsr≠lane y x fpsr ↔
      (((unpack x false).cls=.snan ∧ (unpack y false).cls=.snan) ∨
       ((unpack x false).cls=.qnan ∧ (unpack y false).cls=.qnan)) ∧ x≠y := by
  have s : sum y x=sum x y := by unfold sum; exact add_comm _ _
  change source 0 x y fpsr≠source 0 y x fpsr ↔ _
  rw [source_eq,source_eq,expected,expected]
  simp only [special_swap (unpack y false) (unpack x false) fpsr,s]
  cases a : (unpack x false).cls <;> cases b : (unpack y false).cls <;>
    simp [nanWord,a,b]
  simpa [quieted] using not_congr (quiet_injective a b)

end RawAdd
