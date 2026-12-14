import Visible

namespace RoundEight
open Arm64 RoundSeven FreshA64.Application

/-- A consumer may hold a subcollection of authenticated negative trial outcomes. The
    number of unrelated outcomes withheld by the data source plays no role. -/
theorem prime_of_partial_transcript {p s f tr} (path : Auth p s f tr) (hit : f.pc=stop.toBitVec)
    (part : Std.HashSet (Nat×Nat)) (observed : ∀ item ∈ part, item ∈ index tr)
    {n : Nat} (yes : sparse part n=true) : Nat.Prime n := by
  apply sparse_prime path hit
  simp only [sparse,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes ⊢
  exact ⟨yes.1,fun d required => observed _ (yes.2 d required)⟩

def portable := Std.HashSet.ofList receipt

private theorem bounded (n : Nat) (mem : n∈expected) : 2≤n := by
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem mem
  exact eq ▸ (RoundSix.checked_trial ⟨j,hj⟩).2.2

theorem portable_accepts {n : Nat} (member : n∈expected) : sparse portable n=true := by
  simp only [sparse,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨bounded n member,?_⟩
  intro d need
  rw [portable,Std.HashSet.mem_ofList,List.contains_iff_mem]
  exact List.mem_flatMap.mpr ⟨n,member,List.mem_map.mpr ⟨d,need,rfl⟩⟩

/-- Precisely the subsets containing the fixed receipt pass every candidate. -/
theorem all_accept_iff (part : Std.HashSet (Nat×Nat)) :
    (∀ n ∈ expected, sparse part n=true) ↔ ∀ item ∈ receipt, item ∈ part := by
  constructor
  · intro accept item mem
    obtain ⟨n,entry,row⟩ := List.mem_flatMap.mp mem
    obtain ⟨d,needed,rfl⟩ := List.mem_map.mp row
    have h := accept n entry
    simp only [sparse,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    exact h.2 d needed
  · intro cover n mem
    simp only [sparse,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨bounded n mem,fun d need => cover _ ?_⟩
    exact List.mem_flatMap.mpr ⟨n,mem,List.mem_map.mpr ⟨d,need,rfl⟩⟩

/-- The 15,244 figure is the optimum over all pair collections for this verifier and
    these 454 candidates. A different kind of primality certificate has a different cost. -/
theorem minimum_size (part : Std.HashSet (Nat×Nat)) (accept : ∀ n ∈ expected, sparse part n=true) :
    15244≤part.size := by
  have sub : receipt ⊆ part.toList := fun _ mem => Std.HashSet.mem_toList.mpr ((all_accept_iff _).mp accept _ mem)
  simpa only [receipt_length, Std.HashSet.length_toList] using receipt_distinct.length_le_of_subset sub

theorem portable_size : portable.size=15244 := by
  apply Nat.le_antisymm _ (minimum_size portable (fun _ => portable_accepts))
  simpa only [portable,receipt_length] using (Std.HashSet.size_ofList_le (l := receipt))

/-- All relied-on pairs are fetched from one original return. The consumer can certify every
    candidate from precisely the 15,244 returned pairs without retaining the other effects. -/
theorem portable_cover (p : Program) (s : State) (entry : Entry (FreshTransfer.project s))
    (running : s.status=.Running) (grants : FreshTransfer.Grants s.mem) :
    ∃ f tr, RoundSix.First p s f tr ∧ receipt.Nodup ∧ receipt.length=15244 ∧
      (∀ item ∈ portable, item ∈ index tr) ∧
      ∀ i : Fin 454, let n := (f.mem.read64 (slot i.val).toBitVec).toNat
        sparse portable n=true ∧ Nat.Prime n := by
  obtain ⟨f,tr,first,_,_,distinct,count,all⟩ := visible_receipt p s entry running grants
  have sub : ∀ item ∈ portable, item ∈ index tr := by simpa only [portable,Std.HashSet.mem_ofList,List.contains_iff_mem] using all
  have path := authenticated_first p s entry running grants first
  have end_pc {x y es} (h : RoundSix.First p x y es) : y.pc=stop.toBitVec := by
    induction h with
    | here _ hit => exact hit
    | next _ _ _ ih => exact ih
  refine ⟨f,tr,first,distinct,count,sub,?_⟩
  obtain ⟨other,_,_,output,unique⟩ := RoundSix.canonical p s entry running grants
  obtain rfl := (unique _ _ first).1
  intro i
  have hi : i.val<expected.length := by simpa only [expected_length] using i.isLt
  have mem := List.getElem_mem (l := expected) hi
  rw [(output.2.2.2 i).trans (getElem!_pos expected i.val hi)]
  have yes := portable_accepts mem
  exact ⟨yes,prime_of_partial_transcript path (end_pc first) portable sub yes⟩

#print axioms minimum_size
#print axioms portable_size
#print axioms portable_cover
end RoundEight
