import SemanticFP.Controls
import SemanticFP.StatusSource
import SemanticFPInput.Registers

namespace SemanticFP.RegisterSource
open SemanticFPInput Arm StatusSource

abbrev Field := Nat × Nat
def field (rows : List (String × Field)) (name : String) : Option Field :=
  (rows.find? fun r => r.1=name).map Prod.snd
def single (rows : List (String × Field)) (name : String) : Option Nat := do
  let (hi,lo) ← field rows name
  if hi=lo then some lo else none

structure ControlLayout where
  rmode : Field
  flush : Nat
  defaultNaN : Nat
  invalid : Nat
  divide : Nat
  overflow : Nat
  underflow : Nat
  inexact : Nat
  denorm : Nat
  ahp : Nat
  flush16 : Nat
  deriving DecidableEq

def parse : Option ControlLayout := do
  return ⟨← field fieldsFPCR "RMode",← single fieldsFPCR "FZ",← single fieldsFPCR "DN",
    ← single fieldsFPCR "IOE",← single fieldsFPCR "DZE",← single fieldsFPCR "OFE",
    ← single fieldsFPCR "UFE",← single fieldsFPCR "IXE",← single fieldsFPCR "IDE",
    ← single fieldsFPCR "AHP",← single fieldsFPCR "FZ16"⟩

def expected : ControlLayout := ⟨(23,22),24,25,8,9,10,11,12,15,26,19⟩
set_option cbv.maxSteps 2000000
theorem source_fields : parse=some expected := by cbv
def layout := parse.get (by rw [source_fields]; rfl)
theorem layout_eq : layout=expected := by simp [layout,source_fields]

def controls (fpcr : UInt32) : Arm.Controls :=
  let f := fpcr.toNat
  let d := layout
  ⟨f/2^d.rmode.2%2^(d.rmode.1+1-d.rmode.2),f.testBit d.flush,f.testBit d.defaultNaN,
    f.testBit d.invalid,f.testBit d.divide,f.testBit d.overflow,f.testBit d.underflow,
    f.testBit d.inexact,f.testBit d.denorm⟩

theorem controls_eq (fpcr : UInt32) : controls fpcr = Arm.controls fpcr := by
  rw [controls,layout_eq]
  rfl

def statusName : Exception → String
  | .invalid => "IOC" | .divZero => "DZC" | .overflow => "OFC" | .underflow => "UFC"
  | .inexact => "IXC" | .denorm => "IDC"

def enableName : Exception → String
  | .invalid => "IOE" | .divZero => "DZE" | .overflow => "OFE" | .underflow => "UFE"
  | .inexact => "IXE" | .denorm => "IDE"

theorem status_enable (exc : Exception) :
    single fieldsFPSR (statusName exc) = some (bitPosition exc) ∧
    single fieldsFPCR (enableName exc) = some (bitPosition exc+8) := by
  cases exc <;> cbv

/-- Link the field names in the 2019 register XML with the computed cumulative
and enable indices in the separately archived ASL exception procedure. -/
theorem handler_fields (exc : Exception) :
    single fieldsFPSR (statusName exc) = some (rule.cumulative exc) ∧
    single fieldsFPCR (enableName exc) = some (rule.cumulative exc+rule.enableOffset) := by
  rw [rule_eq]
  cases exc <;> exact status_enable _

/-- Apply an exception to the raw AArch64 registers using the two named XML
fields. Missing fields are reported to the caller of this checked adapter. -/
def a64 (exc : Exception) (fpcr : UInt32) (fpsr : Nat) : Option StatusSource.Result := do
  let enable ← single fieldsFPCR (enableName exc)
  let sticky ← single fieldsFPSR (statusName exc)
  return if fpcr.toNat.testBit enable then .implementationDefinedTrap else .a64 (fpsr ||| (1 <<< sticky))

theorem a64_eq (exc : Exception) (fpcr : UInt32) (fpsr : Nat) :
    a64 exc fpcr fpsr = some (StatusSource.process exc fpcr.toNat fpsr 0 false) := by
  obtain ⟨status,enable⟩ := handler_fields exc
  unfold a64
  rw [status,enable,StatusSource.process,StatusSource.rule_eq]
  rfl

def inexactFPSR (old : Nat) (ix : Bool) : Nat :=
  if ix then
    match a64 .inexact 0 old with
    | some (.a64 x) => x | _ => old
  else old

theorem inexact_eq (old : Nat) (ix : Bool) : inexactFPSR old ix = Arm.updateFPSR old ix := by
  rw [← StatusSource.inexact_eq,inexactFPSR,StatusSource.inexactFPSR,a64_eq]
  cases ix <;> simp [StatusSource.process_eq,StatusSource.bitPosition]

end SemanticFP.RegisterSource
