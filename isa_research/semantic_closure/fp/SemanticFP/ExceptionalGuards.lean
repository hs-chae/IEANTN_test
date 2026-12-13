import SemanticFP.Reference
import SemanticFPInput.Guards

namespace SemanticFP.Guard
open SemanticFP.Arm SemanticFPInput
open Expr

private def i1 := var Variable.inf1
private def i2 := var Variable.inf2
private def z1 := var Variable.zero1
private def z2 := var Variable.zero2
private def s1 := var Variable.sign1
private def s2 := var Variable.sign2

private def sumGuards (subtract : Bool) : List Expr :=
  [and (and i1 i2) (eq s1 (if subtract then s2 else neg s2)),
   or (and i1 (eq s1 (const false))) (and i2 (eq s2 (const subtract))),
   or (and i1 (eq s1 (const true))) (and i2 (eq s2 (const (!subtract)))),
   and (and z1 z2) (eq s1 (if subtract then neg s2 else s2))]
private def mulGuards : List Expr :=
  [or (and i1 z2) (and z1 i2),or i1 i2,or z1 z2]
private def divGuards : List Expr :=
  [or (and i1 i2) (and z1 z2),or i1 z2,or z1 i2]

set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem parse_add : addGuardLines.mapM parse = some (sumGuards false) := by cbv
private theorem parse_sub : subGuardLines.mapM parse = some (sumGuards true) := by cbv
private theorem parse_mul : mulGuardLines.mapM parse = some mulGuards := by cbv
private theorem parse_div : divGuardLines.mapM parse = some divGuards := by cbv

private def lines : Operator → List String
  | .add => addGuardLines | .sub => subGuardLines | .mul => mulGuardLines | .div => divGuardLines
private def body : Operator → List Expr
  | .add => sumGuards false | .sub => sumGuards true | .mul => mulGuards | .div => divGuards
theorem source_parses (op : Operator) : (lines op).mapM parse = some (body op) := by
  cases op
  exact parse_add
  exact parse_sub
  exact parse_mul
  exact parse_div

/-- Ordered selection in the Arm 'if/elsif' chain, after NaN processing. -/
def selected (op : Operator) (env : Variable → Bool) : Option Nat :=
  let guards := ((lines op).mapM parse).get (by rw [source_parses]; rfl)
  guards.findIdx? (eval env)

def finiteEnv (a b : Value) : Variable → Bool
  | .inf1 | .inf2 => false
  | .zero1 => decide (a.magnitude=0) | .zero2 => decide (b.magnitude=0)
  | .sign1 => a.sign | .sign2 => b.sign
def finite (op : Operator) (a b : Value) := selected op (finiteEnv a b)

theorem selection (op : Operator) (env : Variable → Bool) :
    selected op env = (body op).findIdx? (eval env) := by
  simp [selected,source_parses]

theorem finite_add (a b : Value) : finite .add a b =
    (if a.magnitude=0 ∧ b.magnitude=0 ∧ a.sign=b.sign then some 3 else none) := by
  rw [finite,selection]
  by_cases x : a.magnitude=0 <;> by_cases y : b.magnitude=0 <;>
    cases h : a.sign <;> cases k : b.sign <;>
    simp [body,sumGuards,finiteEnv,eval,i1,i2,z1,z2,s1,s2,x,y,h,k,List.findIdx?_cons]

theorem finite_sub (a b : Value) : finite .sub a b =
    (if a.magnitude=0 ∧ b.magnitude=0 ∧ (a.sign != b.sign) then some 3 else none) := by
  rw [finite,selection]
  by_cases x : a.magnitude=0 <;> by_cases y : b.magnitude=0 <;>
    cases h : a.sign <;> cases k : b.sign <;>
    simp [body,sumGuards,finiteEnv,eval,i1,i2,z1,z2,s1,s2,x,y,h,k,List.findIdx?_cons]

theorem finite_mul (a b : Value) : finite .mul a b =
    (if a.magnitude=0 ∨ b.magnitude=0 then some 2 else none) := by
  rw [finite,selection]
  by_cases x : a.magnitude=0 <;> by_cases y : b.magnitude=0 <;>
    simp [body,mulGuards,finiteEnv,eval,i1,i2,z1,z2,x,y,List.findIdx?_cons]

theorem finite_div (a b : Value) : finite .div a b =
    (if b.magnitude=0 then (if a.magnitude=0 then some 0 else some 1)
     else if a.magnitude=0 then some 2 else none) := by
  rw [finite,selection]
  by_cases x : a.magnitude=0 <;> by_cases y : b.magnitude=0 <;>
    simp [body,divGuards,finiteEnv,eval,i1,i2,z1,z2,x,y,List.findIdx?_cons]

end SemanticFP.Guard
