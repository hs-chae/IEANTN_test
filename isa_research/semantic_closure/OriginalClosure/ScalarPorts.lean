import OriginalClosure.ScalarDecode

namespace OriginalClosure.Scalar
open SemanticFP.Procedure

inductive Scope | whole | active deriving DecidableEq, Repr
structure VectorRules where
  last : Nat
  fallbackBits : Nat
  onTrue : Scope
  onFalse : Scope
  deriving DecidableEq

private def writeScope (depth : Nat) : Reader Scope :=
  (expect depth (tokens! "_Z [ n ] = ZeroExtend ( value ) ;") *> pure .whole) <|>
  (expect depth (tokens! "_Z [ n ] < vlen - 1 : 0 > = ZeroExtend ( value ) ;") *> pure .active)

def vectorRules : Reader VectorRules := do
  expect 0 (tokens! "V [ integer n ] = bits ( width ) value")
  let last ← nat (← one 4 (tokens! "assert n >= 0 && n <= ? ;"))
  expect 4 (tokens! "assert width IN { 8 , 16 , 32 , 64 , 128 } ;")
  let base ← nat (← one 4 (tokens! "integer vlen = if IsSVEEnabled ( PSTATE . EL ) then VL else ? ;"))
  expect 4 (tokens! "if ConstrainUnpredictableBool ( Unpredictable_SVEZEROUPPER ) then")
  let t ← writeScope 8
  expect 4 (tokens! "else")
  let f ← writeScope 8
  expect 0 (tokens! "bits ( width ) V [ integer n ]")
  let readLast ← nat (← one 4 (tokens! "assert n >= 0 && n <= ? ;"))
  liftValue (ensure (readLast==last))
  expect 4 (tokens! "assert width IN { 8 , 16 , 32 , 64 , 128 } ;")
  expect 4 (tokens! "return _Z [ n ] < width - 1 : 0 > ;")
  return ⟨last,base,t,f⟩

theorem vector_source : readAll vectorRules ScalarXML.rowsV=some ⟨31,128,.whole,.active⟩ := by cbv
def vport := (readAll vectorRules ScalarXML.rowsV).get (by rw [vector_source]; rfl)
theorem vport_eq : vport=⟨31,128,.whole,.active⟩ := by simp [vport,vector_source]

/-- The full Z register consists of 64-bit words. VLEN is in words, the platform
    supplies whether SVE is enabled and the permitted unpredictable choice. -/
def writeZ {words : Nat} (old : Fin words → UInt64) (value : UInt64)
    (sve zeroUpper : Bool) (vl : Nat) (j : Fin words) : UInt64 :=
  let active := if sve then vl else vport.fallbackBits / 64
  let scope := if zeroUpper then vport.onTrue else vport.onFalse
  if scope == .whole || j.val < active then (if j.val=0 then value else 0) else old j

theorem writeZ_classification {words : Nat} (old : Fin words → UInt64) (value : UInt64)
    (sve zeroUpper : Bool) (vl : Nat) (j : Fin words) :
    writeZ old value sve zeroUpper vl j =
      if zeroUpper || j.val < (if sve then vl else 2) then (if j.val=0 then value else 0) else old j := by
  cases zeroUpper <;> simp [writeZ,vport_eq]

theorem low128 {words : Nat} (old : Fin words → UInt64) (value : UInt64)
    (sve zeroUpper : Bool) (vl : Nat) (active : 2≤vl) (j : Fin words) (low : j.val<2) :
    writeZ old value sve zeroUpper vl j = if j.val=0 then value else 0 := by
  rw [writeZ_classification]
  have small : j.val < (if sve then vl else 2) := by split <;> omega
  simp [small]

/-- Complete observational criterion for the two allowed destination outcomes. -/
theorem choices_eq_iff {words : Nat} (old : Fin words → UInt64) (value : UInt64)
    (sve : Bool) (vl : Nat) (vmin : 2≤vl) :
    writeZ old value sve true vl = writeZ old value sve false vl ↔
      ∀ j : Fin words, (if sve then vl else 2) ≤ j.val → old j=0 := by
  have pos : 0 < (if sve then vl else 2) := by split <;> omega
  constructor
  · intro same j outside
    have h := congrFun same j
    have ne : j.val≠0 := by omega
    simpa [writeZ_classification,not_lt.mpr outside,ne,eq_comm] using h
  · intro zeros
    funext j
    by_cases inside : j.val < (if sve then vl else 2)
    · simp [writeZ_classification,inside]
    · have ne : j.val≠0 := by omega
      simp [writeZ_classification,inside,ne,zeros j (le_of_not_gt inside)]

/-- Access-control inputs are the values resolved by the architecture helper
    calls and system-register fields at this privilege level. -/
structure Controls where
  el : Fin 4
  host : Bool
  fpen1 : BitVec 2
  el2Enabled : Bool
  virtHost : Bool
  e2h : Bool
  tge : Bool
  fpen2 : BitVec 2
  tfp2 : Bool
  hasEL3 : Bool
  tfp3 : Bool

abbrev Trap := Option (Fin 4)

private def level : String → Reader (Fin 4)
  | "EL1" => pure 1 | "EL2" => pure 2 | "EL3" => pure 3 | _ => failure

private def disabled (fpen : BitVec 2) (conditional : Bool) : Bool :=
  match fpen.toNat with | 1 => conditional | 3 => false | _ => true

def readTrap : Reader (Controls → Trap) := do
  expect 0 (tokens! "AArch64 . CheckFPAdvSIMDTrap ( )")
  expect 4 (tokens! "if PSTATE . EL IN { EL0 , EL1 , EL2 } && EL2Enabled ( ) then")
  expect 8 (tokens! "if HaveVirtHostExt ( ) && HCR_EL2 . E2H == '1' then")
  expect 12 (tokens! "case CPTR_EL2 . FPEN of")
  expect 16 (tokens! "when ' x0 ' disabled = TRUE ;")
  expect 16 (tokens! "when '01' disabled = PSTATE . EL == EL0 && HCR_EL2 . TGE == '1' ;")
  expect 16 (tokens! "when '11' disabled = FALSE ;")
  let virt ← level (← one 12 (tokens! "if disabled then AArch64 . AdvSIMDFPAccessTrap ( ? ) ;"))
  expect 8 (tokens! "else")
  let ordinary ← level (← one 12 (tokens! "if CPTR_EL2 . TFP == '1' then AArch64 . AdvSIMDFPAccessTrap ( ? ) ;"))
  expect 4 (tokens! "if HaveEL ( EL3 ) then")
  let monitor ← level (← one 8 (tokens! "if CPTR_EL3 . TFP == '1' then AArch64 . AdvSIMDFPAccessTrap ( ? ) ;"))
  expect 4 (tokens! "return ;")
  return fun c =>
    let lower := if c.virtHost && c.e2h then
      (if disabled c.fpen2 (c.el==0 && c.tge) then some virt else none)
      else (if c.tfp2 then some ordinary else none)
    (if c.el.val < 3 && c.el2Enabled then lower else none).or
      (if c.hasEL3 && c.tfp3 then some monitor else none)

def readAccess (high : Controls → Trap) : Reader (Controls → Trap) := do
  expect 0 (tokens! "AArch64 . CheckFPAdvSIMDEnabled ( )")
  expect 4 (tokens! "if PSTATE . EL IN { EL0 , EL1 } && ! IsInHost ( ) then")
  expect 8 (tokens! "case CPACR_EL1 . FPEN of")
  expect 12 (tokens! "when ' x0 ' disabled = TRUE ;")
  expect 12 (tokens! "when '01' disabled = PSTATE . EL == EL0 ;")
  expect 12 (tokens! "when '11' disabled = FALSE ;")
  let dest ← level (← one 8 (tokens! "if disabled then AArch64 . AdvSIMDFPAccessTrap ( ? ) ;"))
  expect 4 (tokens! "AArch64 . CheckFPAdvSIMDTrap ( ) ;")
  return fun c => if c.el.val < 2 && !c.host && disabled c.fpen1 (c.el==0) then some dest else high c

def readWrapper : Reader Unit := do
  expect 0 (tokens! "CheckFPAdvSIMDEnabled64 ( )")
  expect 4 (tokens! "AArch64 . CheckFPAdvSIMDEnabled ( ) ;")

def parsedAccess : Option (Controls → Trap) := do
  readAll readWrapper ScalarXML.rowsWrapper
  let hi ← readAll readTrap ScalarXML.rowsTrap
  readAll (readAccess hi) ScalarXML.rowsAccess

def expectedTarget (c : Controls) : Trap :=
  if c.el.val < 2 && !c.host && disabled c.fpen1 (c.el==0) then some 1 else
  if c.el.val < 3 && c.el2Enabled &&
    (if c.virtHost && c.e2h then disabled c.fpen2 (c.el==0 && c.tge) else c.tfp2) then some 2 else
  if c.hasEL3 && c.tfp3 then some 3 else none

set_option cbv.maxSteps 1000000
private theorem access_source : parsedAccess.isSome=true := by cbv
def trapTarget := parsedAccess.get access_source

theorem trap_classification (c : Controls) : trapTarget c=expectedTarget c := by
  have compiled : parsedAccess = some (fun x : Controls =>
    if x.el.val < 2 && !x.host && disabled x.fpen1 (x.el==0) then some (1 : Fin 4) else
    (if x.el.val < 3 && x.el2Enabled then
       (if x.virtHost && x.e2h then
         (if disabled x.fpen2 (x.el==0 && x.tge) then some 2 else none)
        else (if x.tfp2 then some 2 else none)) else none).or
      (if x.hasEL3 && x.tfp3 then some 3 else none)) := by cbv
  rw [trapTarget,Option.get_of_eq_some access_source compiled]
  unfold expectedTarget
  dsimp only
  cases a : (decide (c.el.val<2) && !c.host && disabled c.fpen1 (c.el==0)) <;>
    cases h : (decide (c.el.val<3) && c.el2Enabled) <;>
    cases v : (c.virtHost && c.e2h) <;> cases d : disabled c.fpen2 (c.el==0 && c.tge) <;>
    cases t : c.tfp2 <;> rfl

end OriginalClosure.Scalar
