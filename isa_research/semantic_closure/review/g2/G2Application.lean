import G2Division
import G2Sites
import LCMClosure.DivisionHandoff

namespace G2Review
open Arm64 BinaryLCM BinaryLCM.Reference BinaryLCM.ASL LCMClosure LCMClosure.UnsignedDivision HOLBridge

set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

def DivisionSite (i : Fin 41) := i.val = 15 ∨ i.val = 21 ∨ i.val = 25
instance (i : Fin 41) : Decidable (DivisionSite i) := by unfold DivisionSite; infer_instance

theorem actual_words : ∀ i : Fin 41, DivisionSite i ↔ select (loadedWord i) = true := by decide +kernel

private theorem actual_actions : ∀ i : Fin 41, DivisionSite i →
    let (n,m,d) := fromWord (loadedWord i)
    loadedWord i = word n m d ∧ FreshTransfer.dmInstr i = Division.division (word n m d) false := by
  decide +kernel

/-- Both the full linked XML dispatch and the repaired historical-division
    dispatch agree on all three reached encodings, independently of their PC. -/
theorem both_sources (i : Fin 41) (member : DivisionSite i) (s : Cpu)
    (bytes : s.mem.read32 s.pc = loadedWord i) :
    divisionTick (Reference.project s) = AslClosure.tick (Reference.project s) := by
  let f := fromWord (loadedWord i)
  obtain ⟨image,op⟩ := actual_actions i member
  have ns : i.val ≠ 34 := by rcases member with h|h|h <;> omega
  have raw := (Reference.load32_project s.mem s.pc).trans bytes
  have sr := source_dispatch (Reference.project s) f.1 f.2.1 f.2.2 (raw.trans image)
  rw [sr,produced,source_tick,show (Reference.project s).mem.fetch32 (Reference.project s).pc = loadedWord i from raw,
    xml_execution i ns,op,Division.execution]
  rfl

theorem repaired_edge (p : CpuProgram Unit Unit) : Edge divisionTick := by
  intro i s pc raw grant store
  rw [at_pc i _ pc]
  exact UnsignedDivision.edge p i s pc raw grant store

/-- Read all 454 results from the final state of the repaired reference for
    every admitted caller. The terminal frame covers every outside byte. -/
theorem returned_buffer (p : CpuProgram Unit Unit) (a : Reference.State) (valid : Reference.ValidEntry a) :
    Buffer divisionTick a :=
  buffer_from_flow divisionTick (follow_edges divisionTick (repaired_edge p)) a valid

theorem historical (p : CpuProgram Unit Unit) (hd : Dusart2018.v1.proposition_5_4)
    (n : ℕ) (hn : 10712529 ≤ n) : ISAConsumer.HistoricalBound n :=
  quantitative_from_result divisionTick
    (certify_buffer divisionTick _ (returned_buffer p _ LanguageReference.initialEntry)) hd n hn

/-- Forgetting Linux-private metadata preserves bytewise instruction execute
    permissions even when it changes the representation of reads. -/
theorem view_fetch_permission (s : Arm64.State) (a : BitVec 64) (n : Nat) :
    (TrialArithmetic.integerView s).mem.canExec a n = s.mem.canExec a n := by
  unfold Mem.canExec
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.allPerm,ih]
    congr 1
    cases h : s.mem.perm a <;> unfold Mem.perm at h <;>
      simp [TrialArithmetic.integerView,Mem.ofFn,Mem.perm,h]

/-- At a reached trial the executable permission is taken from the actual
    Linux memory; the bytes and quotient state come from the same edge. -/
theorem actual_trial (s : Arm64.State) {n d : Nat} (trial : RoundSix.AtTrial s n d) :
    divisionTick (Reference.project (TrialArithmetic.integerView s)) =
      some (Reference.project (TrialArithmetic.integerView (TrialArithmetic.quotientState s))) := by
  let v := TrialArithmetic.integerView s
  have loc : v.pc = BinaryLCM.site 21 := trial.pc
  have old : s.mem.canExec s.pc 4 = true := trial.pc ▸ trial.grants.code 21
  have grant : v.mem.canExec v.pc 4 = true := (view_fetch_permission s s.pc 4).trans old
  have guard : CheckedDivision.FetchOK v :=
    ⟨(aligned_iff _).mp (loc ▸ (Platform.sitePlatform 21).1),by rw [show v.pc = 0x400054#64 from loc]; decide,grant⟩
  have bytes : v.mem.read32 v.pc = word 11 12 13 := trial.word
  have one := (exact_division v (FreshTransfer.project v) (ArchitecturalEq.refl _) true 11 12 13 bytes).1
  rw [ite_eq_left guard] at one
  exact one

#print axioms both_sources
#print axioms historical
#print axioms actual_trial
end G2Review
