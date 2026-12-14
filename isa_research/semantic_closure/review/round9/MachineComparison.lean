import MinimumCover
import MonotoneCosts

namespace RoundEight.MinimumCover
open Arm64 FreshTransfer FreshA64.Application WeightedCover
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem returned_pool_eq {s f : State} (output : OriginalOutput s f) : returnedPool f=expected.toFinset := by
  ext q
  constructor
  · intro mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    have hi : i.val<expected.length := by simpa only [expected_length] using i.isLt
    rw [(output.2.2.2 i).trans (getElem!_pos expected i.val hi)]
    exact List.mem_toFinset.mpr (List.getElem_mem hi)
  · intro mem
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp mem)
    let i : Fin 454 := ⟨j,by simpa only [expected_length] using hj⟩
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    exact (output.2.2.2 i).trans ((getElem!_pos expected j hj).trans eq)

private theorem original_cost : (∑ q ∈ expected.toFinset, weight q)=15244 := by decide +kernel

/-- One authenticated original first return supplies the cardinality-minimizing buffer and
    its 15,244-pair cost. The external pool of cost 15,213 minimizes every monotone per-prime
    cost on the entire fixed real interval. -/
theorem original_and_optimum (p : Program) (s : State) (entry : Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, RoundSix.First p s f tr ∧ RoundSeven.Auth p s f tr ∧
      (∀ item ∈ RoundSeven.receipt, item∈RoundSeven.index tr) ∧
      (returnedPool f).card=454 ∧ Covers (returnedPool f) ∧
      (∀ other, Covers other → (returnedPool f).card≤other.card) ∧
      Covers primes.toFinset ∧ (∑ q ∈ primes.toFinset, weight q)=15213 ∧
      (∑ q ∈ returnedPool f, weight q)=(∑ q ∈ primes.toFinset, weight q)+31 ∧
      ∀ (cost : Nat → Nat), Monotone cost → ∀ other, Covers other →
        (∑ q ∈ primes.toFinset, cost q)≤∑ q ∈ other, cost q := by
  obtain ⟨f,tr,walk,cover,size,small⟩ := returned_minimizes p s entry running grants
  obtain ⟨g,es,_,output,unique⟩ := RoundSix.canonical p s entry running grants
  obtain ⟨rfl,rfl⟩ := unique _ _ walk
  obtain ⟨_,_,first,_,_,_,_,all⟩ := RoundSeven.visible_receipt p s entry running grants
  obtain ⟨_,rfl⟩ := unique _ _ first
  have path := RoundSeven.authenticated_first p s entry running grants walk
  obtain ⟨alt,weightAlt,_⟩ := weighted_optimum
  refine ⟨_,_,walk,path,all,size,cover,small,alt,weightAlt,?_,fun c m pool h => monotone_cost_optimum c m pool h⟩
  rw [returned_pool_eq output,original_cost,weightAlt]

#print axioms original_and_optimum
end RoundEight.MinimumCover
