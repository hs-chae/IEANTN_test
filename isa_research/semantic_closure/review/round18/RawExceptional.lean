import RawOrder
import RawInvalid

namespace RawAdd
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource

theorem left_signal {x y} (s : (unpack x false).cls=.snan) (fpsr : Nat) :
    lane x y fpsr=some (quieted x,fpsr ||| 1) := by
  rw [lane,source_eq,expected]
  simp [nanWord,s,quieted]

theorem right_signal {x y} (first : (unpack x false).cls≠.snan) (s : (unpack y false).cls=.snan) (fpsr : Nat) :
    lane x y fpsr=some (quieted y,fpsr ||| 1) := by
  rw [lane,source_eq,expected]
  simp [nanWord,first,s,quieted]

theorem left_quiet {x y} (q : (unpack x false).cls=.qnan) (other : (unpack y false).cls≠.snan) (fpsr : Nat) :
    lane x y fpsr=some (x,fpsr) := by
  rw [lane,source_eq,expected]
  simp [nanWord,q,other]

theorem right_quiet {x y} (a : (unpack x false).cls≠.qnan) (b : (unpack x false).cls≠.snan)
    (q : (unpack y false).cls=.qnan) (fpsr : Nat) :
    lane x y fpsr=some (y,fpsr) := by
  rw [lane,source_eq,expected]
  simp [nanWord,q,a,b]

theorem both_infinite {x y} (a : (unpack x false).cls=.infinity) (b : (unpack y false).cls=.infinity) (fpsr : Nat) :
    lane x y fpsr =
      if (unpack x false).sign=(unpack y false).sign then some (AddOverflow.infinity (unpack x false).sign,fpsr)
      else some (0x7ff8000000000000,fpsr ||| 1) := by
  rw [lane,source_eq,expected]
  cases s : (unpack x false).sign <;> cases t : (unpack y false).sign <;>
    simp [nanWord,specialWord,action,a,b,s,t,OperandBody.signValue]

theorem infinite_finite {x y} (inf : (unpack x false).cls=.infinity) (fin : Finite y) (fpsr : Nat) :
    lane x y fpsr=some (AddOverflow.infinity (unpack x false).sign,fpsr) ∧
    lane y x fpsr=some (AddOverflow.infinity (unpack x false).sign,fpsr) := by
  change source 0 x y fpsr=_ ∧ source 0 y x fpsr=_
  rw [source_eq,source_eq,expected,expected]
  obtain yzero|yn := fin <;> cases s : (unpack x false).sign <;>
    simp_all [nanWord,specialWord,action,OperandBody.signValue]

/-- A status-only observer sees *no* order sensitivity among the 2^128 pairs.
    Exactly the quieted/sign-preserving payload accounts for the word asymmetry. -/
theorem status_swap (x y : UInt64) (fpsr : Nat) :
    (lane x y fpsr).map Prod.snd=(lane y x fpsr).map Prod.snd := by
  by_cases eq : lane x y fpsr=lane y x fpsr
  · rw [eq]
  obtain ⟨cases',_⟩ := (swap_iff x y fpsr).1 eq
  rcases cases' with ⟨s,t⟩|⟨q,r⟩
  · simp [left_signal s fpsr,left_signal t fpsr]
  · rw [left_quiet q (by simp [r]) fpsr,left_quiet r (by simp [q]) fpsr]
    rfl

end RawAdd

open Lean Meta Elab Command
run_cmd liftTermElabM do
  for (root,wanted) in [
      (`RawAdd.status_swap,[`RawAdd.swap_iff,`RawAdd.left_signal,`RawAdd.left_quiet]),
      (`RawAdd.both_infinite,[`RawAdd.source_eq,`RawAdd.special_eq,`RawAdd.nan_eq])] do
    OriginalClosure.ValueAudit.requirePaths root wanted []
    let axioms ← Lean.collectAxioms root
    unless axioms.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axioms}"
    logInfo m!"AXIOMS {root} {axioms}"
