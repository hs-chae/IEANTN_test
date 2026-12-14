import AslClosure.CacheSource
import AslClosure.StageBranch

namespace AslClosure.Ports.Cache
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

noncomputable def field (b : Banks) (name : String) : Option Bool := do
  let (bank,word) ← viaCurrent b [("EL",0)]
  fieldBit (← layout) bank false word name

theorem field_i (b : Banks) : field b "I" = some (b.el1.getLsbD 12) := by
  rw [field,user_reg,layout_bound]; rfl
theorem field_c (b : Banks) : field b "C" = some (b.el1.getLsbD 2) := by
  rw [field,user_reg,layout_bound]; rfl
theorem field_wxn (b : Banks) : field b "WXN" = some (b.el1.getLsbD 19) := by
  rw [field,user_reg,layout_bound]; rfl

/-- Complete the register realization with both cache enables.
Existing A, E0E, EE and WXN observations survive for all three bank words. -/
def configured (b : Banks) : Banks := {b with el1 := b.el1 ||| 0x1004}
theorem configured_fields (b : Banks) :
    field (configured b) "I" = some true ∧ field (configured b) "C" = some true ∧
    field (configured b) "WXN" = field b "WXN" ∧
    readField (configured b) 0 "A" = readField b 0 "A" ∧
    readField (configured b) 0 "E0E" = readField b 0 "E0E" ∧
    readField (configured b) 1 "EE" = readField b 1 "EE" := by
  rw [field_i,field_c,field_wxn,field_wxn,user_field,user_field,user_field,user_field,kernel_field,kernel_field]
  change some ((b.el1 ||| 0x1004).getLsbD 12) = some true ∧ some ((b.el1 ||| 0x1004).getLsbD 2) = some true ∧
    some ((b.el1 ||| 0x1004).getLsbD 19) = some (b.el1.getLsbD 19) ∧
    some ((b.el1 ||| 0x1004).getLsbD 1) = some (b.el1.getLsbD 1) ∧
    some ((b.el1 ||| 0x1004).getLsbD 24) = some (b.el1.getLsbD 24) ∧
    some ((b.el1 ||| 0x1004).getLsbD 25) = some (b.el1.getLsbD 25)
  simp

def pe := configured (Stage.enable userBanks)

noncomputable def wxn := (field pe "WXN").getD false

theorem wxn_clear : wxn = false := by rw [wxn,field_wxn]; rfl

noncomputable def regime32 : Option Bool := do
  let level ← controlling "EL" [("EL",0)]
  LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult» .el32 {el := level.toNat}

theorem regime64 : regime32 = some false := by
  rw [regime32,controlling_EL0]
  exact (congrFun (congrFun LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult».corresponds
    .el32) {el := 1}).trans Platform.Configuration.level1_64

private def disabledSvc (mode : Memory.Access) (using32 i c : Option Bool) : Service (Option Bool) Bool where
  condition ts _ := match ts with
    | ["ELUsingAArch32","(","S1TranslationRegime","(",")",")"] => using32
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["enable","=","if","acctype","=","=","AccType_IFETCH","then","SCTLR","[","]",".I","else","SCTLR","[","]",".C"] =>
      return .next (some (← if mode == .fetch then i else c))
    | ["return","enable","=","=","'0'"] => return .returned f (!(← f))
    | _ => none

noncomputable def disabledFor (b : Banks) (mode : Memory.Access) : Option Bool := do
  let p ← path .disabled
  let .returned _ v ← p.run (disabledSvc mode regime32 (field b "I") (field b "C")) none | none
  return v

theorem disabled_for (b : Banks) (m : Memory.Access) :
    disabledFor b m = some (!(if m == .fetch then b.el1.getLsbD 12 else b.el1.getLsbD 2)) := by
  rw [disabledFor,parsed,regime64,field_i,field_c]
  cases m <;> rfl

theorem configured_on (b : Banks) (m : Memory.Access) : disabledFor (configured b) m = some false := by
  rw [disabled_for]
  cases m <;> simp [configured]

theorem prior_off (m : Memory.Access) : disabledFor (Stage.enable userBanks) m = some true := by
  rw [disabled_for]
  cases m <;> rfl

private def indexedSvc (banks : Banks) (level : BitVec 2) : Service (Option (BitVec 64)) (BitVec 64) where
  condition _ _ := none
  «matches» e p _ := match e,p with
    | ["regime"],["EL1"] => some (level == 1)
    | ["regime"],["EL2"] => some (level == 2)
    | ["regime"],["EL3"] => some (level == 3)
    | _,_ => none
  atom ts f := do
    match ts with
    | ["bits","(","64",")","r"] => return .next none
    | ["r","=","MAIR_EL1"] => return .next (some banks.el1)
    | ["r","=","MAIR_EL2"] => return .next (some banks.el2)
    | ["r","=","MAIR_EL3"] => return .next (some banks.el3)
    | ["return","r"] => return .returned f (← f)
    | _ => none

def indexedMAIR (b : Banks) (el : BitVec 2) : Option (BitVec 64) := do
  let p ← path .indexed
  let .returned _ v ← p.run (indexedSvc b el) none | none
  return v

private def currentSvc (indexed : Option (BitVec 64)) : Service Unit (BitVec 64) where
  condition _ _ := none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["return","MAIR","[","S1TranslationRegime","(",")","]"] => return .returned f (← indexed)
    | _ => none

noncomputable def mair (b : Banks) : Option (BitVec 64) := do
  let p ← path .current
  let el ← controlling "EL" [("EL",0)]
  let .returned _ v ← p.run (currentSvc (indexedMAIR b el)) () | none
  return v

theorem mair_el0 (b : Banks) : mair b = some b.el1 := by
  rw [mair,parsed,controlling_EL0]
  change (do
    let .returned _ x ← (code .current).run (currentSvc (indexedMAIR b 1)) () | none
    return x) = _
  rw [indexedMAIR,parsed]
  rfl

end AslClosure.Ports.Cache
