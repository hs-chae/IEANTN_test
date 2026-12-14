import EventTrials
import Mathlib.Data.Fintype.BigOperators
namespace RoundSix
open Arm64 FreshTransfer FreshA64.Application
set_option maxRecDepth 65536
set_option maxHeartbeats 0

abbrev TrialIndex := Sigma fun i : Fin expected.length => Fin (expected[i.val].sqrt-1)

def observation (v : TrialIndex) : Arm64.Effect :=
  .divOp .W64 false (.ofNat 64 expected[v.1.val]) (.ofNat 64 (v.2.val+2))

private theorem divisor_range (v : TrialIndex) :
    (v.2.val+2)*(v.2.val+2)≤expected[v.1.val] := by
  apply Nat.le_sqrt.mp
  have bound := v.2.isLt
  omega

theorem trial_count : Fintype.card TrialIndex=64190 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  decide +kernel

theorem observation_injective : Function.Injective observation := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  replace h : (BitVec.ofNat 64 expected[i.val] = BitVec.ofNat 64 expected[k.val]) ∧
      (BitVec.ofNat 64 (j.val+2)=BitVec.ofNat 64 (l.val+2)) := by
    simpa [observation] using h
  have bounded (v : Fin expected.length) : expected[v.val]<2^64 :=
    (checked_trial v).2.1 ▸ expected[v.val].toUInt64.toNat_lt
  have val (n : Nat) (hh : n<2^64) : (BitVec.ofNat 64 n).toNat=n := Nat.mod_eq_of_lt hh
  have num := congrArg BitVec.toNat h.1
  rw [val _ (bounded i),val _ (bounded k)] at num
  have distinct : expected.Nodup := by decide +kernel
  have eq : i=k := Fin.ext (distinct.getElem_inj_iff.mp num)
  subst k
  have den := congrArg BitVec.toNat h.2
  have small (v : Fin (expected[i.val].sqrt-1)) : v.val+2<2^64 := by
    have sq := divisor_range ⟨i,v⟩
    change (v.val+2)*(v.val+2)≤expected[i.val] at sq
    have := bounded i
    nlinarith
  rw [val _ (small j),val _ (small l)] at den
  obtain rfl : j=l := Fin.ext (by omega)
  rfl

/-- The unique original trace contains at least 64,190 distinct unsigned-division observations. -/
theorem reached_count (p : Program) (s : Arm64.State) (entry : Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, First p s f tr ∧ (∀ t es, First p s t es → t=f ∧ es=tr) ∧
      64190 ≤ ((tr.filter (fun e => match e with
        | .divOp .W64 false _ _ => true | _ => false)).toFinset).card := by
  classical
  obtain ⟨f,tr,first,_,only,ev⟩ := trial_events p s entry running grants
  let observed := (tr.filter (fun e => match e with
      | .divOp .W64 false _ _ => true | _ => false)).toFinset
  have found (v : TrialIndex) : observation v ∈ observed := by
    obtain ⟨_,_,pre,tail,_,_,_,_,_,eq,_⟩ := ev v.1 (v.2.val+2) (by omega) (divisor_range v)
    simp [observed,observation,eq]
  let F (v : TrialIndex) : ↥observed := ⟨observation v,found v⟩
  have injective : Function.Injective F := fun _ _ h => observation_injective (congrArg Subtype.val h)
  have bound := Fintype.card_le_of_injective F injective
  rw [trial_count,Fintype.card_coe] at bound
  exact ⟨f,tr,first,only,bound⟩

#print axioms reached_count
end RoundSix
