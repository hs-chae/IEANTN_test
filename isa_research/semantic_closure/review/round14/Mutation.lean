import RowPartition

namespace RoundFourteen

private def bounds0 : Event := ⟨.bound,412397,125⟩
private def test2 : Event := ⟨.test,3299,2⟩
private def guard3 : Event := ⟨.guard,3299,3⟩
private def wrong : Event := ⟨.guard,3299,4⟩
private def test3 : Event := ⟨.test,3299,3⟩

theorem prefix_schedule :
    schedule=bounds0::test2::guard3::test3::schedule.drop 4 := by
  have h : schedule.take 4 = [bounds0,test2,guard3,test3] := by decide +kernel
  calc
    schedule = schedule.take 4 ++ schedule.drop 4 := (List.take_append_drop ..).symm
    _ = _ := congrArg (· ++ schedule.drop 4) h

def edited (xs : List Event) : List Event := xs.set 2 wrong

/-- One guard operand changes. Every PC classification and every remainder-test
    operand survives, but exactly one adjacent guard/test operand match is lost. -/
private theorem edit_prefix (tail : List Event) :
    let xs := bounds0::test2::guard3::test3::tail;
    edited xs ≠ xs ∧
    (edited xs).map Event.site=xs.map Event.site ∧
    (edited xs).filter (fun e => e.site == .test)=xs.filter (fun e => e.site == .test) ∧
    (tally none (edited xs)).reused + 1 = (tally none xs).reused := by
  dsimp only
  refine ⟨?_,rfl,rfl,?_⟩
  · intro eq
    have head := congrArg (fun ys : List Event => (ys[2]?.map Event.denominator)) eq
    change (some 4 : Option UInt64) = some 3 at head
    contradiction
  · change (0 + (0 + (0 + (0 + (tally (some test3) tail).reused)))) + 1 =
      0 + (0 + (0 + (1 + (tally (some test3) tail).reused)))
    omega

theorem edit_rejected (xs : List Event) (full : xs=schedule) :
    edited xs ≠ xs ∧
    (edited xs).map Event.site=xs.map Event.site ∧
    (edited xs).filter (fun e => e.site == .test)=xs.filter (fun e => e.site == .test) ∧
    (tally none (edited xs)).reused + 1 = (tally none xs).reused := by
  rw [full,prefix_schedule]
  exact edit_prefix _

end RoundFourteen
