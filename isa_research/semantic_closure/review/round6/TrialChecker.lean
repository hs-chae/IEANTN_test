import GapCertificate
import Std.Data.HashSet.Lemmas

namespace RoundSix.Checker
open Arm64 FreshTransfer

def operands : Effect → Option (Nat×Nat)
  | .divOp .W64 false a b => some (a.toNat,b.toNat)
  | _ => none

/-- Compute the unsigned-division operand index once per input trace. -/
def index (tr : List Effect) : Std.HashSet (Nat×Nat) :=
  Std.HashSet.ofList (tr.filterMap operands)

def accepts (observed : Std.HashSet (Nat×Nat)) (q : Nat) : Bool :=
  decide (2≤q) && (List.range (q.sqrt+1)).all fun d =>
    decide (d<2 ∨ ((q,d) ∈ observed ∧ q%d≠0))

private theorem operands_iff {e : Effect} {q d : Nat} :
    operands e=some (q,d) ↔ ∃ a b, e=.divOp .W64 false a b ∧ a.toNat=q ∧ b.toNat=d := by
  constructor
  · intro eq
    cases e <;> first | contradiction | skip
    case divOp w signed a b =>
      cases w <;> cases signed <;> simp [operands] at eq
      exact ⟨_,_,rfl,eq⟩
  · rintro ⟨a,b,rfl,rfl,rfl⟩
    rfl

theorem accepts_iff (tr : List Effect) (q : Nat) :
    accepts (index tr) q=true ↔ TrialEvidence tr q := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨size,all⟩
    refine ⟨size,?_⟩
    intro d lo sq
    obtain ⟨seen,rem⟩ := (all d (by have := Nat.le_sqrt.mpr sq; omega)).resolve_left (by omega)
    have mem : (q,d)∈tr.filterMap operands := by simpa [index] using seen
    obtain ⟨e,member,h⟩ := List.mem_filterMap.mp mem
    obtain ⟨a,b,rfl,num,den⟩ := operands_iff.mp h
    exact ⟨a,b,member,num,den,num ▸ den ▸ rem⟩
  · rintro ⟨size,all⟩
    refine ⟨size,?_⟩
    intro d range
    by_cases low : d<2
    · exact .inl low
    · obtain ⟨a,b,member,num,den,rem⟩ := all d (by omega) (Nat.le_sqrt.mp (by omega))
      refine .inr ⟨?_,num ▸ den ▸ rem⟩
      have mem : (q,d)∈tr.filterMap operands :=
        List.mem_filterMap.mpr ⟨_,member,operands_iff.mpr ⟨a,b,rfl,num,den⟩⟩
      simpa [index] using mem

theorem checked_cover (p : Program) (s : State) (entry : FreshA64.Application.Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, First p s f tr ∧ (∀ t es, First p s t es → t=f ∧ es=tr) ∧
      ∀ {x : ℝ}, 3273≤x → x<89693 → ∃ i : Fin 454,
        let n := (f.mem.read64 (FreshA64.Application.slot i.val).toBitVec).toNat
        accepts (index tr) n=true ∧ Nat.Prime n ∧ x<n ∧ (n:ℝ)<x+x/125 := by
  obtain ⟨f,tr,first,only,cover⟩ := from_trials p s entry running grants
  refine ⟨f,tr,first,only,?_⟩
  intro x lo hi
  obtain ⟨i,cert,_,below,above⟩ := cover lo hi
  have yes := (accepts_iff ..).mpr cert
  exact ⟨i,yes,((accepts_iff ..).mp yes).prime,below,above⟩

private theorem list_check (tr : List Effect) (q : Nat) : accepts (index tr) q =
    (decide (2≤q) && (List.range (q.sqrt+1)).all fun d =>
      decide (d<2 ∨ ((q,d) ∈ tr.filterMap operands ∧ q%d≠0))) := by
  simp [accepts,index]

private def sample (q : Nat) (ds : List Nat) :=
  ds.map fun d => Effect.divOp .W64 false (.ofNat 64 q) (.ofNat 64 d)

theorem controls :
    accepts (index (sample 13 [2,3])) 13 = true ∧
    accepts (index (sample 13 [2,2])) 13 = false ∧
    accepts (index (sample 49 [2,3,4,5,6,7])) 49 = false := by
  simp only [list_check]
  decide +kernel

#print axioms checked_cover
end RoundSix.Checker
