import LCMClosure.WriteHistory
import ISAConsumer.Audit

namespace LCMClosure.NativeStore
open Arm64 BinaryLCM HOLBridge.SiteMemory

/-- At every real input the prime witnessing the cover is both present in the
    final buffer and read back immediately after a reached original-backed STR. -/
theorem stored_cover (p : CpuProgram Unit Unit) (a : Reference.State) (valid : Reference.ValidEntry a) :
    ∃ returned, Reference.FirstReturn tick returned (some a) ∧
      ∀ {x : ℝ}, 3273 ≤ x → x < 89693 →
        ∃ (i : Fin FreshA64.Application.expected.length) (before after : Reference.State),
          Prefix tick a before ∧ before.pc = 0x400088 ∧ tick before = some after ∧
          (result before).history = [.inl (access false (BinaryLCM.slot i.val))] ∧
          let q := (after.mem.read64 (BinaryLCM.slot i.val)).toNat
          q ∈ Reference.readback returned ∧ Nat.Prime q ∧ x < q ∧ (q : ℝ) < x + x/125 := by
  obtain ⟨returned,reaches,buffer,_⟩ := caller p a valid
  refine ⟨returned,reaches,?_⟩
  intro x lo hi
  have verified : BinaryLCM.check 3273 89693 (Reference.readback returned) = true :=
    buffer ▸ ISAConsumer.expected_checked
  obtain ⟨q,member,prime,lower,upper⟩ := BinaryLCM.covered_of_returned _ verified lo hi
  have inExpected : q ∈ FreshA64.Application.expected := buffer ▸ member
  obtain ⟨idx,validIdx,word⟩ := List.getElem_of_mem inExpected
  let i : Fin FreshA64.Application.expected.length := ⟨idx,validIdx⟩
  obtain ⟨before,after,path,pc,_,_,_,_,step,_,_,event,_,readWord⟩ := each_write p a valid i
  have small : (q : ℝ) < 100000 := by linarith
  have short : q < 2^64 := (show q < 100000 by exact_mod_cast small).trans (by decide)
  have value : (after.mem.read64 (BinaryLCM.slot i.val)).toNat = q := by
    rw [readWord,show FreshA64.Application.expected[i.val] = q from word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt short]
  refine ⟨i,before,after,path,pc,step,event,?_⟩
  simpa only [value] using And.intro member ⟨prime,lower,upper⟩

/-- The historical surplus is derived from words read at the source write
    events. Primehood, the real cover and both strict inequalities use those words. -/
theorem quantitative_from_stores (p : CpuProgram Unit Unit) (hd : Dusart2018.v1.proposition_5_4)
    (n : ℕ) (hn : 10712529 ≤ n) : ISAConsumer.HistoricalBound n := by
  obtain ⟨_,_,cover⟩ := stored_cover p _ LanguageReference.initialEntry
  have finite : BinaryLCM.FiniteCover := by
    intro x lo hi
    obtain ⟨i,_,after,_,_,_,_,_,prime,lower,upper⟩ := cover lo hi
    exact ⟨(after.mem.read64 (BinaryLCM.slot i.val)).toNat,prime,lower,upper⟩
  obtain ⟨m,bound,gain⟩ := BinaryLCM.quantitative_of_finite finite hd n hn
  refine ⟨m,?_,bound,gain⟩
  by_contra! hz
  have : m = 0 := by omega
  subst m
  simp only [ArithmeticFunction.map_zero,Nat.cast_zero] at gain
  exact (not_lt_of_ge (by positivity)) gain

end LCMClosure.NativeStore

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let root := `LCMClosure.NativeStore.quantitative_from_stores
  for n in [root,`LCMClosure.NativeStore.stored_cover] do
    let axs ← collectAxioms n
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {n}: {axs}"
    let info ← getConstInfo n
    logInfo m!"CHECKED {n}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths root
    [`LCMClosure.NativeStore.stored_cover,`LCMClosure.NativeStore.each_write,`LCMClosure.NativeStore.caller,
     `HOLBridge.SiteMemory.raw_outcomes,`HOLBridge.DeepMind.read64_graph,
     `BinaryLCM.covered_of_returned,`BinaryLCM.quantitative_of_finite]
    [`LCMClosure.NativeStore.historical,`LCMClosure.quantitative,`LCMSourcePV.prime_cover_checked]
