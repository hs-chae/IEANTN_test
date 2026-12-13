import ASL.CoreAgreement
import ASL.MultiplySites
import ASL.StaticHelpers
import ASL.DecodeEndpoint
import ASL.DecodeLaneBindings

set_option maxRecDepth 15000
namespace BinaryLCM.Reference
open BinaryLCM.ASL

/-- Read an output from a relational language semantics. The site theorems exhibit
a terminating execution and prove uniqueness before simplifying this choice. -/
private noncomputable def result {α : Type} (p : α → Prop) : Option α := by
  classical exact if h : ∃ x, p x then some (Classical.choose h) else none

private theorem result_of {α : Type} {p : α → Prop} {v : α} (hv : p v)
    (unique : ∀ w, p w → w = v) : result p = some v := by
  classical
  unfold result
  split
  · exact congrArg some (unique _ (Classical.choose_spec _))
  · rename_i hn; exact (hn ⟨v,hv⟩).elim

theorem locals_unique {s x y} (hx : Local.Terminates s x) (hy : Local.Terminates s y) : x = y := by
  induction hx with
  | done e =>
    cases hy with
    | done => rfl
    | next m _ => change none = some _ at m; contradiction
  | @next s t e h _ ih =>
    cases hy with
    | done => change none = some _ at h; contradiction
    | next m k => cases Option.some.inj (h.symm.trans m); exact ih k

def isMultiply (f : String) := ["umulh.xml","madd.xml","msub.xml","udiv.xml"].contains f
def isPlatform (f : String) := f == "str_reg_gen.xml" || f == "ret.xml"

/-- Complete text on the input side of the interpreter for each operation. -/
def inputBytes (file : String) : Option (List Nat) :=
  if isMultiply file then (Multiply.sourceText file).map fun s => s.toList.map Char.toNat
  else if file == "str_reg_gen.xml" then some ((String.intercalate "\n" PlatformInputs.strRegText).toList.map Char.toNat)
  else if file == "ret.xml" then some ((String.intercalate "\n" PlatformInputs.retText).toList.map Char.toNat)
  else OperationSource.raw file

theorem inputBytes_match (file : String) : inputBytes file = OperationSource.raw file := by
  by_cases a : file = "umulh.xml"; · subst file; exact LaneSources.operation_umulh.symm
  by_cases b : file = "madd.xml"; · subst file; exact LaneSources.operation_madd.symm
  by_cases c : file = "msub.xml"; · subst file; exact LaneSources.operation_msub.symm
  by_cases d : file = "udiv.xml"; · subst file; exact LaneSources.operation_udiv.symm
  by_cases e : file = "str_reg_gen.xml"; · subst file; exact LaneSources.operation_str_reg_gen.symm
  by_cases f : file = "ret.xml"; · subst file; exact LaneSources.operation_ret.symm
  simp [inputBytes,isMultiply,a,b,c,d,e,f]

abbrev Operation := Decoded → Local.Env → State → Option State

noncomputable def dispatch (platform : Operation) (d : Decoded) (env : Local.Env) (s : State) :=
  if isMultiply d.file then result (Multiply.SourceStep d env s)
  else if isPlatform d.file then platform d env s
  else CoreLanguage.exec CoreLanguage.jumpPC d env s

/-- Input is the fetched little-endian word. Decode walks the Arm XML tree.
The static Decode/Postdecode executes by its unbounded natural semantics. -/
noncomputable def executeWord (platform : Operation) (word : BitVec 32) (s : State) : Option State := do
  let d ← XML.decode Documents.tree0 Documents.document word.toNat
  let entry ← DocumentInput.state d
  let env ← result (SourceLocals.Terminates entry)
  let raw ← DocumentInput.executeBytes d
  let interpreted ← inputBytes d.file
  guard (raw = interpreted)
  dispatch platform d env s

private theorem raw_exists (i : Fin 41) (d : Decoded)
    (hd : decode (loadedWord i).toNat = some d) : (OperationSource.raw d.file).isSome = true := by
  have h : d.file = CoreLanguage.fileAt i := by simpa [hd] using CoreLanguage.files_checked i
  rw [h]
  exact (by decide : ∀ k : Fin 41, (OperationSource.raw (CoreLanguage.fileAt k)).isSome = true) i

theorem executeWord_at (i : Fin 41) (d : Decoded)
    (hd : decode (loadedWord i).toNat = some d) (s : State) (platform : Operation) :
    executeWord platform (loadedWord i) s = dispatch platform d (Local.frozenEnv i) s := by
  obtain ⟨d',cfg,hx,_,hs,term,he⟩ := xml_decode_parameters i
  have hx' := (XMLChecks.all_sites i).trans hd
  cases Option.some.inj (hx'.symm.trans hx)
  have ev := result_of (SourceLocals.terminates_iff.mpr term) (fun _ h => locals_unique (SourceLocals.terminates_iff.mp h) term)
  cases hr : OperationSource.raw d.file with
  | none => have := raw_exists i d hd; simp [hr] at this
  | some bytes =>
    simp [executeWord, hx',hs,ev,he,inputBytes_match,hr,guard]

theorem dispatch_mul {d : Decoded} (hm : isMultiply d.file = true) (env : Local.Env)
    (s t : State) (h : Multiply.exec d env s = some t) (platform : Operation) :
    dispatch platform d env s = some t := by
  simp only [dispatch,hm,ite_true]
  exact result_of ((Multiply.exec_iff ..).mp h) (fun w hw =>
    Option.some.inj (((Multiply.exec_iff ..).mpr hw).symm.trans h))

end BinaryLCM.Reference
