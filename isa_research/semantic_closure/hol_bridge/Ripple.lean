import Logic
import Init.Data.BitVec.Bitblast

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace HOLBridge.Ports
/-- The logic is the native HOL gate checked against the same token stream. -/
def digitGraph (a b c p q r : Bool) : Prop :=
  digit.eval (Env.nil (φ := fun _ => Nat)) False (a=true) (b=true) (c=true) (p=true) (q=true) (r=true)

def addGraph (x y s : BitVec 64) : Prop :=
  ripple.eval (Env.nil (φ := fun _ => Nat)) (fun i : Nat => x.getLsbD i = true)
    (fun i : Nat => y.getLsbD i = true) (fun i : Nat => s.getLsbD i = true) False (0 : Nat) (fun i : Nat => i+1) (fun i : Nat => i+1<64)

private theorem add_wires (x y s : BitVec 64) : addGraph x y s ↔
  digitGraph false false false (x.getLsbD 0) (y.getLsbD 0) (s.getLsbD 0) ∧
    ∀ i, i+1 < 64 → digitGraph (x.getLsbD i) (y.getLsbD i) (s.getLsbD i)
         (x.getLsbD (i+1)) (y.getLsbD (i+1)) (s.getLsbD (i+1)) := by
  exact (Logic.ripple_iff (fun _ => Nat) (fun i : Nat => x.getLsbD i=true)
    (fun i : Nat => y.getLsbD i=true) (fun i : Nat => s.getLsbD i=true)
    False (0 : Nat) (fun i : Nat => i+1) (fun i : Nat => i+1<64)).trans (by
      simp only [digitGraph,Bool.false_eq_true])

private theorem stepDigit (x y : BitVec 64) (i : Nat) (h : i+1 < 64) :
    (x+y).getLsbD (i+1) = (x.getLsbD (i+1) ^^ y.getLsbD (i+1) ^^
      ((x.getLsbD i && y.getLsbD i) ||
        ((x.getLsbD i || y.getLsbD i) && !(x+y).getLsbD i))) := by
  rw [BitVec.getLsbD_add h, BitVec.getLsbD_add (by omega : i < 64), BitVec.carry_succ]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;>
    cases x.getLsbD (i+1) <;> cases y.getLsbD (i+1) <;> rfl

private theorem firstDigit (x y : BitVec 64) :
    (x+y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  rw [BitVec.getLsbD_add (by decide : 0 < 64), BitVec.carry_zero, Bool.xor_false]

/-- Complete original BitVec addition obeys the shared 64-digit ripple graph.
    The inverse implication excludes every extraneous successor. -/
theorem addGraph_iff (x y s : BitVec 64) : addGraph x y s ↔ s = x + y := by
  simp only [add_wires,digitGraph,Logic.digit_iff,Bool.false_and,Bool.false_or,
    Bool.and_false,Bool.xor_false]
  constructor
  · rintro ⟨base,step⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    induction i with
    | zero => exact base.trans (firstDigit x y).symm
    | succ i ih =>
      rw [step i hi, ih (by omega), stepDigit x y i hi]
  · rintro rfl
    exact ⟨firstDigit x y,stepDigit x y⟩

#print axioms addGraph_iff
end HOLBridge.Ports
