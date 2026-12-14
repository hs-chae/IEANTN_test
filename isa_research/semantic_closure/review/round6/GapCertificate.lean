import EventTrials

namespace RoundSix
open Arm64 FreshTransfer
open FreshA64.Application (expected)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

def gaps (a b : Nat) : List Nat → Bool
  | [] => decide (b≤a)
  | q::rest => decide (a<q ∧ 125*q<126*a) && gaps q b rest

theorem selectGap {a b : Nat} {xs : List Nat} (h : gaps a b xs=true)
    {x : ℝ} (lo : a≤x) (hi : x<b) :
    ∃ q ∈ xs, x < q ∧ (q:ℝ) < x+x/125 := by
  induction xs generalizing a with
  | nil =>
    have stop : b≤a := by simpa [gaps] using h
    have : (b:ℝ) ≤ a := by exact_mod_cast stop
    linarith
  | cons q rest ih =>
    simp only [gaps,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases top : x<q
    · refine ⟨q,List.mem_cons_self,top,?_⟩
      have e : 125*(q:ℝ)<126*a := by exact_mod_cast h.1.2
      linarith
    · obtain ⟨n,mem,spec⟩ := ih h.2 (le_of_not_gt top)
      exact ⟨n,List.mem_cons_of_mem _ mem,spec⟩

/-- All evidence below is decidable from the actual trace and one candidate. -/
def TrialEvidence (tr : List Effect) (n : Nat) : Prop :=
  2≤n ∧ ∀ d : Nat, 2≤d → d*d≤n →
    ∃ a b : BitVec 64, Effect.divOp .W64 false a b ∈ tr ∧
      a.toNat=n ∧ b.toNat=d ∧ a.toNat%b.toNat≠0

theorem TrialEvidence.prime {tr n} (h : TrialEvidence tr n) : Nat.Prime n := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1,?_⟩
  intro d low high dv
  obtain ⟨a,b,_,num,den,nonzero⟩ := h.2 d low (Nat.le_sqrt.mp high)
  rw [num,den] at nonzero
  exact nonzero (Nat.mod_eq_zero_of_dvd dv)

theorem from_trials (p : Program) (s : State) (entry : FreshA64.Application.Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, First p s f tr ∧ (∀ t es, First p s t es → t=f ∧ es=tr) ∧
      ∀ {x : ℝ}, 3273≤x → x<89693 → ∃ i : Fin 454,
        let n := (f.mem.read64 (FreshA64.Application.slot i.val).toBitVec).toNat
        TrialEvidence tr n ∧ Nat.Prime n ∧ x<n ∧ (n:ℝ)<x+x/125 := by
  obtain ⟨f,tr,walk,output,only,ev⟩ := trial_events p s entry running grants
  refine ⟨f,tr,walk,only,?_⟩
  intro x lo hi
  have edges : gaps 3273 89693 expected=true := by decide +kernel
  obtain ⟨q,mem,below,above⟩ := selectGap edges lo hi
  obtain ⟨j,hj,atj⟩ := List.getElem_of_mem mem
  let i : Fin expected.length := ⟨j,hj⟩
  let idx : Fin 454 := ⟨j,by simpa only [FreshA64.Application.expected_length] using hj⟩
  have val : (f.mem.read64 (FreshA64.Application.slot idx.val).toBitVec).toNat=q :=
    (output.2.2.2 idx).trans ((getElem!_pos expected j hj).trans atj)
  refine ⟨idx,?_⟩
  dsimp only
  rw [val]
  have sz : q<2^64 := by
    have small := expected[j].toUInt64.toNat_lt
    rw [(checked_trial i).2.1,atj] at small
    exact small
  have cert : TrialEvidence tr q := by
    refine ⟨atj ▸ (checked_trial i).2.2,?_⟩
    intro d low high
    obtain ⟨a,b,pre,tail,_,_,_,_,_,shape,rem⟩ := ev i d low (atj ▸ high)
    have hd : d<2^64 := by nlinarith
    have num : (BitVec.ofNat 64 expected[j]).toNat=q := by
      rw [atj]; exact Nat.mod_eq_of_lt sz
    have den : (BitVec.ofNat 64 d).toNat=d := Nat.mod_eq_of_lt hd
    exact ⟨_,_,shape ▸ (by simp [i]),num,den,by rw [num,den,←atj]; exact rem⟩
  exact ⟨cert,cert.prime,below,above⟩

theorem historical (p : Program) (s : State) (entry : FreshA64.Application.Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem) (hd : Dusart2018.v1.proposition_5_4)
    (n : ℕ) (hn : 10712529 ≤ n) : ISAConsumer.HistoricalBound n := by
  obtain ⟨f,_,_,_,cover⟩ := from_trials p s entry running grants
  have complete : BinaryLCM.FiniteCover := by
    intro x lo hi
    obtain ⟨i,cert,_,lower,upper⟩ := cover lo hi
    exact ⟨_,cert.prime,lower,upper⟩
  obtain ⟨m,lt,gain⟩ := BinaryLCM.quantitative_of_finite complete hd n hn
  refine ⟨m,?_,lt,gain⟩
  by_contra! hz
  have : m=0 := by omega
  subst m
  simp only [ArithmeticFunction.map_zero,Nat.cast_zero] at gain
  exact (not_lt_of_ge (by positivity)) gain

#print axioms from_trials
#print axioms historical
end RoundSix
