import ASLLang.Orr
import ASLLang.Decoder
import ASLLang.Arithmetic
import ASLLang.ArithmeticMultiply
import ASLLang.Fields
import ASLLang.Rebind
import ASLLang.FirstReturn

namespace BinaryLCM.LanguageReference
open Lean Meta Elab Command BinaryLCM.ASL BinaryLCM.Reference

theorem arithmetic_equal : (@Arithmetic.addWithCarry 63) = CoreLanguage.sumCall :=
  funext fun x => funext fun y => funext fun c => Arithmetic.addWithCarry_eq x y c

/-- Monomorphic entry matching the 64-bit machine's register contract. -/
def carry64 := @Arithmetic.addWithCarry 63

private def bindings : List (Name × Name × Name) := [
  (`BinaryLCM.ASL.CoreLanguage.sumCall,`BinaryLCM.LanguageReference.carry64,
     `BinaryLCM.LanguageReference.arithmetic_equal),
  (`BinaryLCM.ASL.CoreLanguage.condCall,`BinaryLCM.LanguageReference.condition,
     `BinaryLCM.LanguageReference.condition_equal),
  (`BinaryLCM.ASL.Offside.Code.run,`BinaryLCM.LanguageReference.ACL.run,
     `BinaryLCM.LanguageReference.control_equal),
  (`BinaryLCM.ASL.Offside.Evaluates,`BinaryLCM.LanguageReference.satisfies,
     `BinaryLCM.LanguageReference.satisfies_equal)]

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
run_cmd liftTermElabM do
  Rebind.build `BinaryLCM.LanguageReference.AtomImage `BinaryLCM.ASL.CoreLanguage.Atom.eval bindings

noncomputable def typedAtom := Fields.atom AtomImage.«BinaryLCM.ASL.CoreLanguage.Atom.eval»
theorem typedAtom_equal : typedAtom = CoreLanguage.Atom.eval :=
  Fields.atom_equal _ AtomImage.«BinaryLCM.ASL.CoreLanguage.Atom.eval».corresponds

private def typedBindings :=
  (`BinaryLCM.ASL.CoreLanguage.Atom.eval,`BinaryLCM.LanguageReference.typedAtom,
    `BinaryLCM.LanguageReference.typedAtom_equal) ::
  (`BinaryLCM.ASL.CoreLanguage.Test.eval,`BinaryLCM.LanguageReference.Fields.evalTest,
    `BinaryLCM.LanguageReference.Fields.evalTest_eq) :: bindings

noncomputable def multiplyStep (d : Decoded) (env : Local.Env) (s t : Reference.State) : Prop :=
  ∃ text code p last, Multiply.sourceText d.file = some text ∧ Offside.program text = some code ∧
    Multiply.params env = some p ∧ satisfies (Arithmetic.multiplyService p) code
      ⟨s,[],none⟩ (.next last) ∧ t = last.state.advance

theorem multiplyStep_equal : multiplyStep = Multiply.SourceStep := by
  funext d e s t
  simp only [multiplyStep,Multiply.SourceStep,Arithmetic.multiply_equal,satisfies_equal]

run_cmd liftTermElabM do
  Rebind.build `BinaryLCM.LanguageReference.CoreImage `BinaryLCM.ASL.CoreLanguage.exec typedBindings

noncomputable def scopedCore := Orr.adapt CoreImage.«BinaryLCM.ASL.CoreLanguage.exec»
theorem scoped_equal : scopedCore = CoreLanguage.exec :=
  Orr.adapt_equal _ CoreImage.«BinaryLCM.ASL.CoreLanguage.exec».corresponds

run_cmd liftTermElabM do
  let src ← getConstInfo `BinaryLCM.ASL.StaticHelpers.sourceCall
  let some target := src.getUsedConstantsAsSet.toList.find? (fun n =>
      privateToUserName n == `BinaryLCM.ASL.StaticHelpers.readUInt)
    | throwError "missing static UInt implementation"
  Rebind.build `BinaryLCM.LanguageReference.Image `BinaryLCM.Reference.tick
    (((target,`BinaryLCM.LanguageReference.staticUInt,`BinaryLCM.LanguageReference.staticUInt_equal) ::
     (`BinaryLCM.ASL.CoreLanguage.exec,`BinaryLCM.LanguageReference.scopedCore,
       `BinaryLCM.LanguageReference.scoped_equal) ::
     (`BinaryLCM.ASL.Multiply.SourceStep,`BinaryLCM.LanguageReference.multiplyStep,
       `BinaryLCM.LanguageReference.multiplyStep_equal) :: typedBindings))

noncomputable def tick := Image.«BinaryLCM.Reference.tick»
theorem tick_eq : tick = Reference.tick := Image.«BinaryLCM.Reference.tick».corresponds

theorem decode_agrees (i : Fin 41) :
    ∃ d st, XML.decode Documents.tree0 Documents.document (loadedWord i).toNat = some d ∧
      toInstr d = some (instruction i) ∧ DocumentInput.state d = some st ∧
      Image.«BinaryLCM.ASL.SourceLocals.Terminates» st (Local.frozenEnv i.val) ∧
      DocumentInput.executeBytes d = OperationSource.raw d.file := by
  rw [Image.«BinaryLCM.ASL.SourceLocals.Terminates».corresponds]
  obtain ⟨d,st,hd,hi,hs,ht,he⟩ := xml_decode_parameters i
  exact ⟨d,st,hd,hi,hs,SourceLocals.terminates_iff.mpr ht,he⟩

theorem step_agrees : LiveAgreement tick := tick_eq ▸ Reference.step_agrees
theorem initialEntry : Reference.ValidEntry (project initialCpu) := Reference.initialEntry
theorem producer_correct (s : Reference.State) (h : Reference.ValidEntry s) :
    ∃ t, Post tick s t ∧ Reference.readback t = reference := transfer step_agrees s h

theorem actual_termination (s : Reference.State) (h : Reference.ValidEntry s) :
    ∃ t n, runCall tick n (some s) = some t ∧ Post tick s t ∧ Reference.readback t = reference := by
  obtain ⟨t,hp,hr⟩ := producer_correct s h
  obtain ⟨n,hn⟩ := hp.returns.terminates
  exact ⟨t,n,hn,hp,hr⟩

/-- The bound and output are uniform over every path of the operational model. -/
theorem all_paths_return (s : Reference.State) (h : Reference.ValidEntry s) :
    ∃ t bound, Post tick s t ∧ Reference.readback t = reference ∧
      ∀ path : Nat → Reference.State, path 0 = s →
        (∀ k, (path k).pc ≠ 0x410020#64 → tick (path k) = some (path (k+1))) →
        ∃ k ≤ bound, path k = t ∧ t.pc = 0x410020#64 := by
  obtain ⟨t,n,hn,post,out⟩ := actual_termination s h
  refine ⟨t,n,post,out,?_⟩
  intro path init steps
  obtain ⟨k,_,le,atReturn,pc⟩ := path_hits_return tick path steps n 0 t (init ▸ hn)
  exact ⟨k,by simpa using le,atReturn,pc⟩

theorem fixed_output_eq : ∃ t, Post tick (project initialCpu) t ∧ Reference.readback t = reference :=
  producer_correct _ initialEntry

end BinaryLCM.LanguageReference
