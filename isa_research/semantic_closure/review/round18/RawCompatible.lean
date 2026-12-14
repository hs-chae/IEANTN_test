import RawFinite

namespace RawAdd
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource ExactTiny

abbrev lane (x y : UInt64) (fpsr : Nat) := source 0 x y fpsr

theorem old_lane {x y fpsr z} (old : ExactTiny.oldLane x y fpsr=some z) : lane x y fpsr=some z := by
  cases eq : sourceBinary .add x y with
  | none => simp [ExactTiny.oldLane,eq] at old
  | some pair =>
    obtain ⟨w,ix⟩ := pair
    simpa [ExactTiny.oldLane,eq] using ((standard_result eq fpsr).trans (by simpa [ExactTiny.oldLane,eq] using old))

theorem tiny_lane {x y fpsr z} (old : ExactTiny.lane x y fpsr=some z) : lane x y fpsr=some z := by
  by_cases d : ExactTiny.Domain x y
  · rw [new_lane _ _ _ d] at old
    rw [←Option.some.inj old]
    have h := tiny_word (Or.inr (normal_kind d.1).1) (Or.inr (normal_kind d.2.1).1) d.2.2.2.1 d.2.2.2.2 fpsr
    have f : frac x y=fraction x y := by
      simp [frac,fraction,counts,Nat.ne_of_gt d.1.1,Nat.ne_of_gt d.2.1.1]
    rw [f] at h
    exact (normal_source d.1 d.2.1 fpsr).trans h
  · exact old_lane (by simpa [ExactTiny.lane,d] using old)

theorem preserves {x y fpsr z} (old : AddOverflow.lane x y fpsr=some z) : lane x y fpsr=some z := by
  cases o : ExactTiny.lane x y fpsr with
  | some v =>
    have eq := (AddOverflow.preserves o).symm.trans old
    exact (tiny_lane o).trans eq
  | none =>
    have a : AddOverflow.add 0 x y fpsr=some z := by simpa [AddOverflow.lane,o] using old
    by_cases d : AddOverflow.Domain x y
    · have r := AddOverflow.accepted d fpsr
      have out := r.symm.trans a
      exact ((normal_source d.1 d.2.1 fpsr).trans (overflow_round d.2.2 fpsr)).trans out
    · rw [AddOverflow.rejected d fpsr] at a
      contradiction

theorem normal_agreement {x y} (a : Normal x) (b : Normal y) (fpsr : Nat) :
    lane x y fpsr=AddOverflow.lane x y fpsr := by
  obtain ⟨w,t,done⟩ := AddOverflow.total a b fpsr
  exact (preserves done).trans done.symm

theorem returned_flags {x y fpsr w t} (h : lane x y fpsr=some (w,t)) :
    ∃ m, Allowed m ∧ t=fpsr ||| m := by
  obtain ⟨v,m,a,eq⟩ := raw_total x y fpsr
  exact ⟨m,a,congrArg Prod.snd (Option.some.inj (h.symm.trans eq))⟩

theorem preserved_bit {x y fpsr w t} (h : lane x y fpsr=some (w,t)) (i : Nat)
    (bit : i≠0 ∧ i≠2 ∧ i≠4) : t.testBit i=fpsr.testBit i := by
  obtain ⟨m,b,rfl⟩ := returned_flags h
  have off : m.testBit i=false := by
    rcases b with rfl|rfl|rfl|rfl
    · simp
    · rw [show (1:Nat)=2^0 from rfl,Nat.testBit_two_pow]; simp [Ne.symm bit.1]
    · rw [show (16:Nat)=2^4 from rfl,Nat.testBit_two_pow]
      simp [Ne.symm bit.2.2]
    · rw [show (20:Nat)=2^2 ||| 2^4 from rfl,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow]
      simp [Ne.symm bit.2.1,Ne.symm bit.2.2]
  simp [Nat.testBit_or,off]

end RawAdd
