import AslClosure.CacheHints

namespace AslClosure.Ports.Cache
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

private structure Frame where
  reg : Option (BitVec 64) := none
  offset : Option Nat := none
  field : Option (BitVec 8) := none
  normal : Option Bool := none
  outer : Option Hint := none
  inner : Option Hint := none
  share : Option Bool := none
  outerShare : Option Bool := none
  tag : Option Bool := none

private def reservedGuard : Tokens :=
  ["(","(","attrfield","<","7",":","4",">","!","=","'0000'","&","&","attrfield","<","7",":",
   "4",">","!","=","'1111'","&","&","attrfield","<","3",":","0",">","=","=","'0000'",")",
   "|","|","(","attrfield","<","7",":","4",">","=","=","'0000'","&","&","attrfield","<","3",
   ":","0",">","!","=","'xx00'",")",")"]

private def decodeSvc (reg : Option (BitVec 64)) (attr : BitVec 3) (sh : BitVec 2) (mte : Option Bool)
    (convert : BitVec 4 → Option Hint) : Service Frame Attrs where
  condition ts f := do
    let v ← f.field
    let hi := v.extractLsb' 4 4
    let lo := v.extractLsb' 0 4
    if ts == reservedGuard then return (hi != 0 && hi != 15 && lo == 0) || (hi == 0 && lo.extractLsb' 0 2 != 0)
    match ts with
    | ["!","HaveMTEExt","(",")","&","&","attrfield","<","7",":","4",">","=","=","'1111'","&","&",
       "attrfield","<","3",":","0",">","=","=","'0000'"] => return !(← mte) && hi == 15 && lo == 0
    | ["attrfield","<","7",":","4",">","=","=","'0000'"] => return hi == 0
    | ["attrfield","<","3",":","0",">","!","=","'0000'"] => return lo != 0
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["MemoryAttributes","memattrs"] => return .next {}
    | ["mair","=","MAIR","[","]"] => return .next {f with reg := some (← reg)}
    | ["index","=","8","*","UInt","(","attr",")"] => return .next {f with offset := some (8*attr.toNat)}
    | ["attrfield","=","mair","<","index","+","7",":","index",">"] =>
      return .next {f with field := some ((← f.reg).extractLsb' (← f.offset) 8)}
    | ["memattrs.tagged","=","FALSE"] => return .next {f with tag := some false}
    | ["memattrs.memtype","=","MemType_Normal"] => return .next {f with normal := some true}
    | ["memattrs.outer","=","LongConvertAttrsHints","(","attrfield","<","7",":","4",">",",","acctype",")"] =>
      return .next {f with outer := some (← convert ((← f.field).extractLsb' 4 4))}
    | ["memattrs.inner","=","LongConvertAttrsHints","(","attrfield","<","3",":","0",">",",","acctype",")"] =>
      return .next {f with inner := some (← convert ((← f.field).extractLsb' 0 4))}
    | ["memattrs.shareable","=","SH","<","1",">","=","=","'1'"] => return .next {f with share := some (sh.getLsbD 1)}
    | ["memattrs.outershareable","=","SH","=","=","'10'"] => return .next {f with outerShare := some (sh == 2)}
    | ["return","MemAttrDefaults","(","memattrs",")"] =>
      return .returned f ⟨← f.normal,← f.inner,← f.outer,← f.share,← f.outerShare,← f.tag⟩
    | _ => none

private def evalDecode (p : Code) (reg : Option (BitVec 64)) (attr : BitVec 3) (sh : BitVec 2) (mte : Option Bool)
    (convert : BitVec 4 → Option Hint) (defaults : Attrs → Option Attrs) : Option Attrs := do
  let .returned _ out ← p.run (decodeSvc reg attr sh mte convert) {} | none
  defaults out

noncomputable def hasMte := LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult» .mte {}
theorem no_mte : hasMte = some false :=
  (congrFun (congrFun LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult».corresponds .mte) {}).trans
    Platform.Configuration.noMTE

noncomputable def decodeFor (control mairRegs : Banks) (mode : Memory.Access) (attr : BitVec 3) (sh : BitVec 2) :
    Option Attrs := do
  evalDecode (← path .decode) (mair mairRegs) attr sh hasMte (hintsFor control mode) defaultsFor

def mairBanks : Banks := ⟨0xff,0,0⟩

private theorem decodeFF (convert : BitVec 4 → Option Hint) (h : Hint) (value : convert 15 = some h)
    (defaults : Attrs → Option Attrs) :
    evalDecode (code .decode) (some 0xff) 0 0 (some false) convert defaults =
      defaults ⟨true,h,h,false,false,false⟩ := by
  have hc : convert = fun n => if n == 15 then some h else convert n := by
    funext n
    split
    · rename_i eq
      have same : n = 15 := beq_iff_eq.mp eq
      rw [same]; exact value
    · rfl
  rw [hc]
  rfl

def expected (disabled : Bool) : Attrs := ⟨true,fullHint disabled,fullHint disabled,disabled,disabled,false⟩

theorem mapped_result (control : Banks) (mode : Memory.Access) :
    decodeFor control mairBanks mode 0 0 =
      some (expected (!(if mode == .fetch then control.el1.getLsbD 12 else control.el1.getLsbD 2))) := by
  rw [decodeFor,parsed,mair_el0,no_mte]
  change evalDecode (code .decode) (some 0xff) 0 0 (some false) _ _ = _
  rw [decodeFF _ _ (full_hints control mode),normal_defaults _ rfl]
  cases !(if mode == .fetch then control.el1.getLsbD 12 else control.el1.getLsbD 2) <;> rfl

theorem old_shareable (mode : Memory.Access) :
    decodeFor (Stage.enable userBanks) mairBanks mode 0 0 = some (expected true) := by
  rw [mapped_result]
  cases mode <;> rfl

theorem realized (b : Banks) (mode : Memory.Access) :
    decodeFor (configured b) mairBanks mode 0 0 = some (expected false) := by
  rw [mapped_result]
  cases mode <;> simp [configured]

end AslClosure.Ports.Cache
