import RawAccuracy
import RawMachine

namespace RawAdd
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource ExactTiny

def invalid (a b : Outcome) : Bool := decide (a.cls=.snan ∨ b.cls=.snan ∨
  a.cls=.infinity ∧ b.cls=.infinity ∧ a.sign≠b.sign)

def exceptional (x y : UInt64) (a b : Outcome) (fpsr : Nat) :=
  (nanWord x y a.cls b.cls fpsr).orElse fun _ => specialWord a b fpsr

private theorem projected (x y : UInt64) (a b : Outcome) (fpsr : Nat) :
    ((exceptional x y a b fpsr).map fun z => z.2.testBit 0).getD (fpsr.testBit 0) =
    (fpsr.testBit 0 || invalid a b) := by
  cases a with | mk ca sa va ea fa da =>
    cases b with | mk cb sb vb eb fb db =>
      cases ca <;> cases cb <;> cases sa <;> cases sb <;>
        simp [exceptional,nanWord,specialWord,action,invalid,Nat.testBit_or,show Nat.testBit 1 0=true from rfl]

private theorem no_special {x y a b fpsr} (h : exceptional x y a b fpsr=none) :
    (a.cls=.zero ∨ a.cls=.nonzero) ∧ (b.cls=.zero ∨ b.cls=.nonzero) := by
  have n : nanWord x y a.cls b.cls fpsr=none := by
    cases eq : nanWord x y a.cls b.cls fpsr <;> simp_all [exceptional]
  have z : specialWord a b fpsr=none := by simpa [exceptional,n] using h
  have nn : a.cls≠.snan ∧ b.cls≠.snan ∧ a.cls≠.qnan ∧ b.cls≠.qnan := by
    unfold nanWord at n; split_ifs at n <;> simp_all
  have aa : action a.cls a.sign b.cls b.sign=none := by simpa [specialWord] using z
  cases ca : a.cls <;> cases cb : b.cls <;> simp_all <;>
    cases sa : a.sign <;> cases sb : b.sign <;> simp [action,sa,sb] at aa

theorem invalid_observer {x y fpsr w t} (actual : lane x y fpsr=some (w,t)) :
    t.testBit 0=(fpsr.testBit 0 || invalid (unpack x false) (unpack y false)) := by
  have obs := projected x y (unpack x false) (unpack y false) fpsr
  rw [←obs]
  have form : expected x y fpsr=(exceptional x y (unpack x false) (unpack y false) fpsr).orElse
      (fun _ => rounded (sum x y) fpsr) := by
    dsimp only [expected,exceptional]
    cases nanWord x y (unpack x false).cls (unpack y false).cls fpsr <;> rfl
  rw [lane,source_eq,form] at actual
  cases e : exceptional x y (unpack x false) (unpack y false) fpsr with
  | some p =>
    obtain ⟨v,q⟩ := p
    simpa [e] using congrArg (fun z : Option (UInt64 × Nat) => (z.map (fun v => v.2.testBit 0)).getD (fpsr.testBit 0)) actual.symm
  | none =>
    obtain ⟨a,b⟩ := no_special e
    obtain ⟨v,m,h,ok⟩ := finite_total a b fpsr
    simp [e,ok] at actual
    have status := actual.2.symm
    rcases h with rfl|rfl|rfl <;> simp [status,Nat.testBit_or,show Nat.testBit 16 0=false from rfl,
      show Nat.testBit 20 0=false from rfl]

theorem vector_invalid {raw d n m} (s t : FreshFP.FFTCore.S)
    (dec : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2)) (al : s.pc.toNat%4=0)
    (actual : vectorStep raw s=some t) :
    t.fpsr.testBit 0=(s.fpsr.testBit 0 || invalid (unpack s.lo[n]! false) (unpack s.lo[m]! false) ||
      invalid (unpack s.hi[n]! false) (unpack s.hi[m]! false)) := by
  obtain ⟨lo,a,_,l⟩ := raw_total s.lo[n]! s.lo[m]! s.fpsr
  obtain ⟨hi,b,_,h⟩ := raw_total s.hi[n]! s.hi[m]! (s.fpsr ||| a)
  rw [Option.some.inj (actual.symm.trans (vector_result s dec al l h))]
  exact (invalid_observer h).trans (by rw [invalid_observer l])

end RawAdd
