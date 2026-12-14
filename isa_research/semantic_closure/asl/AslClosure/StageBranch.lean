import AslClosure.StageMode

namespace AslClosure.Ports.Stage
open BinaryLCM.ASL BinaryLCM.Reference
set_option maxRecDepth 42000
set_option maxHeartbeats 10000000
attribute [local irreducible] readField

structure Branch where
  walk : String
  direct : String
  permissionOn : Bool
  permissionOff : Bool
  deriving DecidableEq

private def boolAssignment (l : Lexer.Line) : Option Bool :=
  match l with
  | (8,["permissioncheck","=","TRUE",";"]) => some true
  | (8,["permissioncheck","=","FALSE",";"]) => some false
  | _ => none

/-- The parser reads the two complete call argument lists, both permission
assignments, and the conditional global update on the enabled path. -/
def parseBranch (lines : List String) : Option Branch := do
  let [ip,s2,walk2,enabled,call,more,on,fetch,write,els,offCall,off] :=
    ((lines.flatMap Lexer.lines).drop 8).take 12 | none
  guard (ip == (4,["ipaddress","=","bits","(","52",")","UNKNOWN",";"]) &&
    s2 == (4,["secondstage","=","FALSE",";"]) && walk2 == (4,["s2fs1walk","=","FALSE",";"]) &&
    enabled == (4,["if","s1_enabled","then"]) && els == (4,["else"]))
  let (8,"S1" :: "=" :: walk :: args) := call | none
  guard (args == ["(","ipaddress",",","TRUE",",","vaddress",",","acctype",",","iswrite",",","secondstage",","] &&
    more == (44,["s2fs1walk",",","size",")",";"]))
  guard (fetch == (8,["if","acctype","=","=","AccType_IFETCH","then"]) &&
    write == (12,["InGuardedPage","=","S1.GP","=","=","'1'",";"]))
  let (8,"S1" :: "=" :: direct :: args) := offCall | none
  guard (args == ["(","vaddress",",","acctype",",","iswrite",")",";"])
  return ⟨walk,direct,← boolAssignment on,← boolAssignment off⟩

def branchPlan : Branch := ⟨"AArch64.TranslationTableWalk","AArch64.TranslateAddressS1Off",true,false⟩
@[simp] theorem permission_on : branchPlan.permissionOn = true := rfl
@[simp] theorem permission_off : branchPlan.permissionOff = false := rfl
theorem branch_parsed : parseBranch walkLines.val = some branchPlan := by decide +kernel
attribute [irreducible] parseBranch

structure WalkResult (α : Type) where
  descriptor : α
  guarded : Option Bool

structure Phase (α : Type) where
  descriptor : α
  permissionCheck : Bool
  inGuardedPage : Option Bool

structure Request where
  address : Address
  mode : Memory.Access
  write : Bool
  size : Nat

inductive Invocation where
  | walk (callee : String) (ipaddress : BitVec 52) (s1Nonsecure : Bool) (address : Address)
      (mode : Memory.Access) (write secondstage s2fs1walk : Bool) (size : Nat)
  | direct (callee : String) (address : Address) (mode : Memory.Access) (write : Bool)

def walkArgs (p : Branch) (ip : BitVec 52) (r : Request) : Invocation :=
  .walk p.walk ip true r.address r.mode r.write false false r.size

def directArgs (p : Branch) (r : Request) : Invocation := .direct p.direct r.address r.mode r.write

def applyBranch (p : Branch) (enabled : Bool) (ip : BitVec 52) (r : Request) (old : Option Bool)
    (resolve : Invocation → Option (WalkResult α)) : Option (Phase α) := do
  let answer ← resolve (if enabled then walkArgs p ip r else directArgs p r)
  let gp ← if enabled && r.mode == .fetch then answer.guarded.map some else some old
  return ⟨answer.descriptor,if enabled then p.permissionOn else p.permissionOff,gp⟩

noncomputable def firstPhase (r : Request) (banks : Banks) (ip : BitVec 52) (old : Option Bool)
    (resolve : Invocation → Option (WalkResult α)) : Option (Phase α) := do
  let p ← parseBranch walkLines.val
  applyBranch p (← projected r.mode banks) ip r old resolve

theorem first_phase (r : Request) (banks : Banks) (ip : BitVec 52) (old : Option Bool)
    (resolve : Invocation → Option (WalkResult α)) :
    firstPhase r banks ip old resolve =
      applyBranch branchPlan (banks.el1.getLsbD 0) ip r old resolve := by
  rw [firstPhase,branch_parsed,evaluated_mode]
  rfl

theorem disabled (r : Request) (banks : Banks) (h : banks.el1.getLsbD 0 = false)
    (ip : BitVec 52) (old : Option Bool) (resolve : Invocation → Option (WalkResult α)) :
    firstPhase r banks ip old resolve = (resolve (directArgs branchPlan r)).map
      (fun v => ⟨v.descriptor,false,old⟩) := by
  rw [first_phase,h]
  cases hx : resolve (directArgs branchPlan r) with
  | none => simp [applyBranch,hx]
  | some x => simp [applyBranch,hx]

theorem enabled_fetch (r : Request) (mode : r.mode = .fetch) (banks : Banks) (h : banks.el1.getLsbD 0 = true)
    (ip : BitVec 52) (old : Option Bool) (resolve : Invocation → Option (WalkResult α)) :
    firstPhase r banks ip old resolve = (do
      let v ← resolve (walkArgs branchPlan ip r)
      let gp ← v.guarded
      return ⟨v.descriptor,true,some gp⟩) := by
  rw [first_phase,h]
  cases hx : resolve (walkArgs branchPlan ip r) with
  | none => simp [applyBranch,hx,mode]
  | some v =>
    cases hv : v.guarded <;> simp [applyBranch,hx,hv,mode]

theorem enabled_data (r : Request) (mode : r.mode ≠ .fetch) (banks : Banks) (h : banks.el1.getLsbD 0 = true)
    (ip : BitVec 52) (old : Option Bool) (resolve : Invocation → Option (WalkResult α)) :
    firstPhase r banks ip old resolve = (resolve (walkArgs branchPlan ip r)).map
      (fun v => ⟨v.descriptor,true,old⟩) := by
  rw [first_phase,h]
  cases hx : resolve (walkArgs branchPlan ip r) with
  | none => simp [applyBranch,hx,mode]
  | some v => simp [applyBranch,hx,mode]

/-- Fill the translation-enable bit while preserving the earlier application-facing
alignment and byte-order observations. All other caller-supplied bank bits survive. -/
def enable (b : Banks) : Banks := {b with el1 := b.el1 ||| 1}

theorem enabled_mode (r : Request) (b : Banks) : projected r.mode (enable b) = some true :=
  (evaluated_mode r.mode (enable b)).trans (by simp [enable])

theorem preserves_fields (b : Banks) :
    readField (enable b) 0 "A" = readField b 0 "A" ∧
    readField (enable b) 0 "E0E" = readField b 0 "E0E" ∧
    readField (enable b) 1 "EE" = readField b 1 "EE" := by
  constructor
  · apply (user_field (enable b) "A").trans
    apply Eq.trans _ (user_field b "A").symm
    change some ((b.el1 ||| 1).getLsbD 1) = some (b.el1.getLsbD 1)
    simp
  constructor
  · apply (user_field (enable b) "E0E").trans
    apply Eq.trans _ (user_field b "E0E").symm
    change some ((b.el1 ||| 1).getLsbD 24) = some (b.el1.getLsbD 24)
    simp
  · apply (kernel_field (enable b) "EE").trans
    apply Eq.trans _ (kernel_field b "EE").symm
    change some ((b.el1 ||| 1).getLsbD 25) = some (b.el1.getLsbD 25)
    simp

def legacyUnknownIP : Option (BitVec 52) := do
  guard (StageInput.unknownBits == "| Type_Bits(n) -> eval_unknown_bits (to_integer loc (eval_expr loc env n))")
  let .bits 52 x ← initial 52 | none
  return BitVec.ofNat 52 x

theorem unknown_is_zero : legacyUnknownIP = some 0 := by rfl

noncomputable def historicalPhase (r : Request) (banks : Banks) (old : Option Bool)
    (resolve : Invocation → Option (WalkResult α)) : Option (Phase α) := do
  firstPhase r banks (← legacyUnknownIP) old resolve

theorem historical_phase (r : Request) (banks : Banks) (old : Option Bool)
    (resolve : Invocation → Option (WalkResult α)) :
    historicalPhase r banks old resolve = applyBranch branchPlan (banks.el1.getLsbD 0) 0 r old resolve := by
  rw [historicalPhase,unknown_is_zero]
  exact first_phase _ _ _ _ _

end AslClosure.Ports.Stage
