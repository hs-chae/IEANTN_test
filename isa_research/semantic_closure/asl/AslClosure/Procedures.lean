import AslClosure.HelperLibrary
import AslClosure.CallDispatch

namespace AslClosure.Legacy
open BinaryLCM.ASL
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

/-- Complete behavior of a source case with ordered bit-pattern/unconditional-return arms.
The first matching label is resolved through the actual locals, globals and enum constants.
Missing arms or values fault. The function never consults a later match after a return. -/
theorem ordered_returns (s : Env) (w value : Nat) (xs : List (Nat × String)) :
    select standard s (.bits w value) (alternatives w xs) =
      match xs.lookup value >>= s.find standard with
      | some v => .returned s v
      | none => .fault s := by
  induction xs with
  | nil => rfl
  | cons kv xs ih =>
    obtain ⟨k,name⟩ := kv
    by_cases h : k = value
    · subst k
      simp only [alternatives,List.foldr_cons,select,bne_self_eq_false,Bool.false_eq_true,
        ite_false,beq_self_eq_true,Bool.not_true,standard,ite_true]
      change exitScope (run standard _ (.ret (.var name))) = _
      simp only [run,Expr.eval,standard,ite_true,List.lookup,beq_self_eq_true]
      change exitScope (match s.find standard name with
          | some z => Outcome.returned (child s) z | none => Outcome.fault (child s)) =
        match s.find standard name with | some z => Outcome.returned s z | none => Outcome.fault s
      cases s.find standard name <;> rfl
    · have a : (k == value) = false := beq_eq_false_iff_ne.mpr h
      have b : (value == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simpa [alternatives,select,a,b,standard,List.lookup] using ih

def invoke (r : Rules) (lib : Library) (name : String) (caller : Env)
    (arguments : List Expr) : Option (Value × Env) := do
  guard (usesBody name)
  let vs ← arguments.mapM (Expr.eval r caller)
  let p ← lib.functions.lookup name
  call r p caller vs

def returned (r : Rules) (lib : Library) (name : String) (width x : Nat) : Option Local.Value := do
  let (v,_) ← invoke r lib name ⟨[],[],lib.constants⟩ [.lit (.bits width x)]
  let .enum _ label _ := v | none
  return .enum label

def decodeHelper (name : String) (width x : Nat) : Option Local.Value := do
  returned (← readRules) (← library) name width x

private def entryFrame (constants : Scope) (n x : Nat) : Env :=
  ⟨[[],[("op",.bits n x)]],[],constants⟩

private def caseResult (s : Env) (x : Nat) (labels : List String) : Outcome :=
  match (labels.zipIdx.map Prod.swap).lookup x >>= s.find standard with
  | some v => .returned s v | none => .fault s

private theorem source_body (w x : Nat) (labels : List String) (constants : Scope) :
    run standard ⟨[[("op",.bits w x)]],[],constants⟩
      (.block (.onCase (.var "op") (alternatives w (labels.zipIdx.map Prod.swap)))) =
    exitScope (caseResult (entryFrame constants w x) x labels) := by
  rw [run]
  apply congrArg exitScope
  rw [run]
  change select standard (entryFrame constants w x) (.bits w x) _ = _
  exact ordered_returns _ _ _ _

private def returnWord (t : Ty) : Outcome → Option Local.Value
  | .returned _ (.enum d k i) => if accepts t (.enum d k i) then some (.enum k) else none
  | _ => none

/-- Source case selection remains an actual premise of both application summary proofs. -/
theorem table_call (lib : Library) (tag domain : String) (n x : Nat) (labels : List String)
    (hp : lib.functions.lookup tag = some (proc tag domain n labels))
    (use : usesBody tag = true) (h : x < 2^n) :
    returned standard lib tag n x = returnWord (.enum domain)
      (exitScope (caseResult (entryFrame lib.constants n x) x labels)) := by
  have ha : bindArgs [("op",Ty.bits n)] [.bits n x] = some [("op",.bits n x)] := by
    simp [bindArgs,accepts,h,guard]
  unfold returned invoke
  simp only [use,guard,ite_true,Expr.eval,List.mapM_cons,List.mapM_nil,hp,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  unfold call
  dsimp only [proc]
  rw [ha]
  simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  rw [source_body]
  cases hout : exitScope (caseResult (entryFrame lib.constants n x) x labels) with
  | returned s v => cases v <;> simp [returnWord,accepts,guard] <;> split <;> rfl
  | _ => rfl

private theorem shift_typed (x : Fin 4) : returned standard standardLibrary "DecodeShift" 2 x =
    Local.call "DecodeShift" [.bits 2 x] := by
  rw [table_call _ _ "ShiftType" _ _ shifts (by rfl) body_dispatch.1 x.isLt]
  exact (by decide +kernel : ∀ y : Fin 4, returnWord (.enum "ShiftType")
    (exitScope (caseResult (entryFrame standardLibrary.constants 2 y) y shifts)) =
    Local.call "DecodeShift" [.bits 2 y]) x

private theorem extend_typed (x : Fin 8) : returned standard standardLibrary "DecodeRegExtend" 3 x =
    Local.call "DecodeRegExtend" [.bits 3 x] := by
  rw [table_call _ _ "ExtendType" _ _ exts (by rfl) body_dispatch.2 x.isLt]
  exact (by decide +kernel : ∀ y : Fin 8, returnWord (.enum "ExtendType")
    (exitScope (caseResult (entryFrame standardLibrary.constants 3 y) y exts)) =
    Local.call "DecodeRegExtend" [.bits 3 y]) x

private theorem invalid (x n : Nat) (tag domain : String) (labels : List String)
    (lib : Library) (use : usesBody tag = true) (h : 2^n ≤ x) (hp : lib.functions.lookup tag = some (proc tag domain n labels)) :
    returned standard lib tag n x = none := by
  simp [returned,invoke,use,Expr.eval,hp,call,bindArgs,proc,accepts,show ¬ x < 2^n by omega,guard]

theorem shift_all (x : Nat) :
    decodeHelper "DecodeShift" 2 x = Local.call "DecodeShift" [.bits 2 x] := by
  rw [decodeHelper,read_checked,library_bound]
  change returned standard standardLibrary "DecodeShift" 2 x = Local.call "DecodeShift" [.bits 2 x]
  by_cases hx : x < 4
  · exact shift_typed ⟨x,hx⟩
  · have h' : 2^2 ≤ x := by omega
    rw [invalid x 2 _ "ShiftType" shifts _ body_dispatch.1 h' (by rfl)]
    simp [Local.call,List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hx :
      ["ShiftType_LSL","ShiftType_LSR","ShiftType_ASR","ShiftType_ROR"].length ≤ x)]

theorem extend_all (x : Nat) :
    decodeHelper "DecodeRegExtend" 3 x = Local.call "DecodeRegExtend" [.bits 3 x] := by
  rw [decodeHelper,read_checked,library_bound]
  change returned standard standardLibrary "DecodeRegExtend" 3 x = Local.call "DecodeRegExtend" [.bits 3 x]
  by_cases hx : x < 8
  · exact extend_typed ⟨x,hx⟩
  · have h' : 2^3 ≤ x := by omega
    rw [invalid x 3 _ "ExtendType" exts _ body_dispatch.2 h' (by rfl)]
    simp [Local.call,List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hx :
      ["ExtendType_UXTB","ExtendType_UXTH","ExtendType_UXTW","ExtendType_UXTX",
       "ExtendType_SXTB","ExtendType_SXTH","ExtendType_SXTW","ExtendType_SXTX"].length ≤ x)]


noncomputable def sourceCalls : Local.Calls
  | "DecodeShift", [.bits 2 x] => decodeHelper "DecodeShift" 2 x
  | "DecodeRegExtend", [.bits 3 x] => decodeHelper "DecodeRegExtend" 3 x
  | name,vs => BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.StaticHelpers.sourceCall» name vs

theorem sourceCalls_equal : sourceCalls =
    BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.StaticHelpers.sourceCall» := by
  funext name vs
  unfold sourceCalls
  split
  · rw [BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.StaticHelpers.sourceCall».corresponds,
      StaticHelpers.call_eq]
    exact shift_all _
  · rw [BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.StaticHelpers.sourceCall».corresponds,
      StaticHelpers.call_eq]
    exact extend_all _
  · rfl

end AslClosure.Legacy
