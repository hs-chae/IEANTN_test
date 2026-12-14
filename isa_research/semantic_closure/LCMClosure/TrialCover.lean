import LCMClosure.TrialWitness
import GapCertificate

namespace LCMClosure.TrialArithmetic
open Arm64 FreshTransfer HOLBridge
open FreshA64.Application (expected)
open HOLBridge.DirectBranch (History)
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

/-- The machine took the fall-through branch for every possible trial divisor.
    The candidate is the actual returned memory word in the same first-return run. -/
def BranchCertificate (p : Program) (s f : Arm64.State) (tr : List Effect) (h : History H) (n : Nat) :=
  2≤n ∧ n<2^64 ∧ ∀ d : Nat, 2≤d → d*d≤n → Retired p s f tr h n d

theorem BranchCertificate.prime {p s f tr} {h : History H} {n}
    (cert : BranchCertificate p s f tr h n) : Nat.Prime n := by
  obtain ⟨size,nn,found⟩ := cert
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨size,?_⟩
  intro d low hi
  have sq := Nat.le_sqrt.mp hi
  have dd : d<2^64 := by nlinarith
  exact retired_nonfactor (found d low sq) nn dd

theorem cover (p : Program) (s : Arm64.State) (h : History H)
    (entry : FreshA64.Application.Entry (project s)) (running : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, RoundSix.First p s f tr ∧ (∀ t es, RoundSix.First p s t es → t=f ∧ es=tr) ∧
      ∀ {x : ℝ}, 3273≤x → x<89693 → ∃ i : Fin 454,
        let n := (f.mem.read64 (FreshA64.Application.slot i.val).toBitVec).toNat
        BranchCertificate p s f tr h n ∧ Nat.Prime n ∧ x<n ∧ (n:ℝ)<x+x/125 := by
  obtain ⟨f,tr,walk,output,only,ev⟩ := same_trace p s h entry running grants
  refine ⟨f,tr,walk,only,?_⟩
  intro x lo hi
  have edges : RoundSix.gaps 3273 89693 expected=true := by decide +kernel
  obtain ⟨q,mem,below,above⟩ := RoundSix.selectGap edges lo hi
  obtain ⟨j,hj,atj⟩ := List.getElem_of_mem mem
  let i : Fin expected.length := ⟨j,hj⟩
  let idx : Fin 454 := ⟨j,by simpa only [FreshA64.Application.expected_length] using hj⟩
  have val : (f.mem.read64 (FreshA64.Application.slot idx.val).toBitVec).toNat=q :=
    (output.2.2.2 idx).trans ((getElem!_pos expected j hj).trans atj)
  have bound := (RoundSix.checked_trial i).2.1 ▸ expected[j].toUInt64.toNat_lt
  have cert : BranchCertificate p s f tr h q := by
    rw [←atj]
    exact ⟨(RoundSix.checked_trial i).2.2,bound,ev i⟩
  exact ⟨idx,by simpa only [val] using And.intro cert ⟨cert.prime,below,above⟩⟩

theorem historical (p : Program) (s : Arm64.State)
    (entry : FreshA64.Application.Entry (project s)) (running : s.status=.Running) (grants : Grants s.mem)
    (hd : Dusart2018.v1.proposition_5_4) (n : ℕ) (hn : 10712529≤n) : ISAConsumer.HistoricalBound n := by
  obtain ⟨f,tr,_,_,provider⟩ := cover p s ([] : History Unit) entry running grants
  have finite : BinaryLCM.FiniteCover := by
    intro x lo hi
    obtain ⟨_,cert,_,below,above⟩ := provider lo hi
    exact ⟨_,cert.prime,below,above⟩
  obtain ⟨m,lt,gain⟩ := BinaryLCM.quantitative_of_finite finite hd n hn
  refine ⟨m,?_,lt,gain⟩
  by_contra! hz
  obtain rfl : m=0 := by omega
  simp only [ArithmeticFunction.map_zero,Nat.cast_zero] at gain
  exact (not_lt_of_ge (by positivity)) gain

end LCMClosure.TrialArithmetic
