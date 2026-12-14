import LCMClosure.DivisionHandoff
import Visible
namespace RoundTwelve
open Arm64 BinaryLCM HOLBridge HOLBridge.StatePorts HOLBridge.Physical
open LCMClosure LCMClosure.PhysicalDivision LCMClosure.TrialArithmetic
open FreshTransfer
open FreshA64.Application (expected)
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-- Every allowed interpretation is a subrelation of this largest one. Outside
    fetched UDIV byte images the source formula permits arbitrary successors. -/
def largest (s _ : Physical.State) : Prop :=
  ∀ n m d, ¬FamilyMemory.bytesAt s.arch (UnsignedDivision.word n m d)

theorem allowed_relations (R : Physical.State → Physical.State → Prop) :
    interpret xudiv R ↔ ∀ s t, R s t → largest s t := by
  rw [exact_original]
  constructor
  · intro H s t st n m d img
    exact H n m d s t img st
  · intro H n m d s t img st
    exact H s t st n m d img

theorem largest_allowed : interpret xudiv largest := (allowed_relations _).mpr (fun _ _ => id)

def zeroImage (s : Physical.State) : Physical.State := {s with arch := {s.arch with bytes := fun _ => 0}}

theorem unconstrained_off_image (s t : Physical.State) : largest (zeroImage s) t := by
  intro n m d image
  have bad := image.2.2.2
  change 0#8 = (UnsignedDivision.word n m d).extractLsb' 24 8 at bad
  simp only [UnsignedDivision.word,Division.word,ite_true] at bad
  bv_decide

theorem source_is_nonidentifying (s t : Physical.State) :
    interpret xudiv PhysicalDivision.empty ∧ interpret xudiv largest ∧
    ¬PhysicalDivision.empty (zeroImage s) t ∧ largest (zeroImage s) t :=
  ⟨PhysicalDivision.original,largest_allowed,id,unconstrained_off_image _ _⟩

def operands (s : Arm64.State) : Nat × Nat :=
  ((s.readReg64 (.gpr 11)).toNat,(s.readReg64 (.gpr 12)).toNat)

structure Witness (p : Program) (entry s : Arm64.State) (tr : List Effect)
    (pair : Nat × Nat) : Prop where
  point : RoundSix.AtTrial s pair.1 pair.2
  operands_eq : operands s=pair
  occurs : ∃ pre tail, DivisionTrace.Before p entry s pre ∧
    tr=pre++stepEffects p s (quotientState s)++tail
  absent : ∀ h R, interpret xudiv R → ∀ t, ¬R (⟨dm s,h⟩ : Physical.State) t
  original : ∀ t, Step p s t ↔ t=quotientState s
  checked : ∀ x, ArchitecturalEq (project s) x → ∀ align, ∃ y,
    FreshA64.stepIn (translatedMap s.mem align) x=some y ∧ ArchitecturalEq (project (quotientState s)) y
  source : UnsignedDivision.source 11 12 13 (Reference.project (integerView s)) =
    some (Reference.project (Division.result (integerView s) divWord false))

def physicalOperands (s : Arch) : Nat × Nat := ((s.regs 11).toNat,(s.regs 12).toNat)

private theorem physical_reads (s : Arm64.State) : physicalOperands (dm s)=operands s := by
  have reg (i : BitVec 5) (hi : i ≠ 31) : (dm s).regs i=s.readReg64 (.gpr i) :=
    (by simpa only [ite_eq_right hi] using (dm_reads s i).1.symm)
  change (((dm s).regs 11).toNat,((dm s).regs 12).toNat)=_
  rw [reg 11 (by decide),reg 12 (by decide)]
  rfl

def keys (divisors : Nat → List Nat) := expected.flatMap fun q => (divisors q).map (q,·)

def ReachedOn (p : Program) (s : Arm64.State) (tr : List Effect) (family : List (Nat × Nat)) : Prop :=
  ∃ select : {v // v∈family} → Arm64.State, Function.Injective select ∧
    Function.Injective (fun k => dm (select k)) ∧ ∀ key, Witness p s (select key) tr key.val

/-- The same authentic first return reaches a distinct Linux and a distinct
    physical architectural prestate for every operand pair in the family. -/
def Reached (p : Program) (s : Arm64.State) (family : List (Nat × Nat)) : Prop :=
  ∃ f tr, RoundSix.First p s f tr ∧ (∀ t es, RoundSix.First p s t es → t=f ∧ es=tr) ∧ ReachedOn p s tr family

private theorem reaches_family (p : Program) (s : Arm64.State) (entry : FreshA64.Application.Entry (project s))
    (run : s.status=.Running) (grants : Grants s.mem) (divisors : Nat → List Nat)
    (range : ∀ q d, d∈divisors q → d*d≤q ∧ 2≤d) : Reached p s (keys divisors) := by
  classical
  obtain ⟨f,tr,walk,unique,visits⟩ := each_trial p s entry run grants
  have existsAt (key : {v // v∈keys divisors}) : ∃ a, Witness p s a tr key.val := by
    rcases key with ⟨⟨q,d⟩,mem⟩
    obtain ⟨v,vin,tail⟩ := List.mem_flatMap.mp mem
    obtain ⟨z,din,eq⟩ := List.mem_map.mp tail
    cases eq
    obtain ⟨sq,two⟩ := range q d din
    obtain ⟨j,hj,atj⟩ := List.getElem_of_mem vin
    let i : Fin expected.length := ⟨j,hj⟩
    have qsmall := (RoundSix.checked_trial i).2.1 ▸ expected[j].toUInt64.toNat_lt
    have small : q<2^64 := atj ▸ qsmall
    have dsmall : d<2^64 := by nlinarith
    obtain ⟨a,pre,tail,past,trial,parts,absent,original,checked⟩ := visits i d two (atj ▸ sq)
    rw [show expected[i.val]=q from atj] at trial
    refine ⟨a,trial,?_,⟨pre,tail,past,parts⟩,absent,original,checked,
      (at_trial p a trial [] (project a) (ArchitecturalEq.refl _) false).2.2.2⟩
    simp only [operands,trial.numerator,trial.denominator,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt dsmall]
  choose select properties using existsAt
  have key (k) : physicalOperands (dm (select k))=k.val :=
    (physical_reads _).trans (properties k).operands_eq
  have distinct : Function.Injective (fun k => dm (select k)) := fun k l eq =>
    Subtype.ext ((key k).symm.trans ((congrArg physicalOperands eq).trans (key l)))
  exact ⟨f,tr,walk,unique,select,(fun _ _ eq => distinct (congrArg dm eq)),distinct,properties⟩

/-- These are exactly the prime-divisor receipt keys needed for this checker. -/
theorem distinct_missing_sites (p : Program) (s : Arm64.State) (entry : FreshA64.Application.Entry (project s))
    (run : s.status=.Running) (grants : Grants s.mem) :
    RoundSeven.receipt.toFinset.card=15244 ∧ Reached p s RoundSeven.receipt := by
  refine ⟨(List.toFinset_card_of_nodup RoundSeven.receipt_distinct).trans RoundSeven.receipt_length,
    reaches_family p s entry run grants _ ?_⟩
  intro q d hd
  obtain ⟨square,prime⟩ := RoundSeven.required_iff.mp hd
  exact ⟨square,prime.two_le⟩

def trialDivisors (q : Nat) := (List.range (q.sqrt+1)).filter (2≤·)
def allTrials := keys trialDivisors

private theorem all_length : allTrials.length=64190 := by decide +kernel

private theorem all_distinct : allTrials.Nodup := by
  have qs : expected.Nodup := by decide +kernel
  apply List.nodup_flatMap.mpr
  refine ⟨fun q _ => (List.Nodup.filter _ List.nodup_range).map (fun _ _ eq => congrArg Prod.snd eq),?_⟩
  apply qs.imp
  intro q z neq x hx hz
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hz
  exact neq (congrArg Prod.fst eq).symm

/-- All trial divisors for the 454 returned words produce 64,190 distinct
    missing physical transitions on a single original run. Other candidates and
    sites may add more transitions of the same opcode. -/
theorem full_trial_sites (p : Program) (s : Arm64.State) (entry : FreshA64.Application.Entry (project s))
    (run : s.status=.Running) (grants : Grants s.mem) :
    allTrials.toFinset.card=64190 ∧ Reached p s allTrials := by
  refine ⟨(List.toFinset_card_of_nodup all_distinct).trans all_length,reaches_family p s entry run grants _ ?_⟩
  intro q d hd
  simp only [trialDivisors,List.mem_filter,List.mem_range,decide_eq_true_eq] at hd
  exact ⟨Nat.le_sqrt.mp (by omega),hd.2⟩

#print axioms full_trial_sites
#print axioms distinct_missing_sites
end RoundTwelve
