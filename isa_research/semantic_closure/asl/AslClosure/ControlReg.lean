import AslClosure.PortLayout
import AslClosure.PortSources

namespace AslClosure.Ports
open BinaryLCM.ASL AslClosure.Legacy
set_option maxRecDepth 28000
set_option maxHeartbeats 8000000

structure Row where
  label : String
  source : String
  deriving BEq, DecidableEq, Repr

private def row (dst : String) : Lexer.Line → Option Row
  | (8,["when",key,x,"=",name,";"]) => if x == dst then some ⟨key,name⟩ else none
  | _ => none

/-- The indexed accessor and zero-argument wrapper share one XML section. The
implicit call has to target this accessor with S1TranslationRegime() as its index. -/
def parseRows (src : String) : Option (List Row) := do
  let (0,["SCTLRType","SCTLR","[","bits","(","2",")",formal,"]"]) ::
    (4,["bits","(","64",")",dst,";"]) :: (4,["case",selector,"of"]) :: rest := Lexer.lines src | none
  guard (selector == formal)
  let (rows,tail) := rest.span fun l => l.2.head? == some "when"
  guard (tail == [(8,["otherwise","Unreachable","(",")",";"]),(4,["return",dst,";"]),
      (0,["SCTLRType","SCTLR","[","]"]),(4,["return","SCTLR","[","S1TranslationRegime","(",")","]",";"])])
  rows.mapM (row dst)

def rows : List Row := [⟨"EL1","SCTLR_EL1"⟩,⟨"EL2","SCTLR_EL2"⟩,⟨"EL3","SCTLR_EL3"⟩]

/-- Check the complete zero-argument overload against the source, including which state field is read. -/
def currentField (src : String) : Option String := do
  let header : Lexer.Line := (0,["bits","(","2",")","S1TranslationRegime","(",")"])
  let [_,(4,["return","S1TranslationRegime","(",fld,")",";"])] :=
    (Lexer.lines src).dropWhile (· != header) | none
  guard (fld.startsWith "PSTATE.")
  return (fld.drop 7).toString

theorem rows_bound : parseRows ctlText.val = some rows := by decide +kernel
theorem current_bound : currentField regimeText.val = some "EL" := by decide +kernel
attribute [irreducible] parseRows currentField

def resolve (levels : Scope) (rs : List Row) : Option (List (Nat × String)) :=
  rs.mapM fun r => do
    let .bits 2 k ← levels.lookup r.label | none
    return (k,r.source)

structure Banks where
  el1 : BitVec 64
  el2 : BitVec 64
  el3 : BitVec 64

def Banks.globals (b : Banks) : Scope :=
  [("SCTLR_EL1",.bits 64 b.el1.toNat),("SCTLR_EL2",.bits 64 b.el2.toNat),
   ("SCTLR_EL3",.bits 64 b.el3.toNat)]

def toArms (rs : List (Nat × String)) : Arms :=
  rs.foldr (fun (k,reg) rest => .arm 2 k none (.set "r" (.var reg)) rest) (.otherwise .unmatched)

/-- The pinned historical interpreter initializes an uninitialized bitvector via
eval_unknown_bits; the selected version constructs a width-preserving zero. -/
def initial (n : Nat) : Option Value := do
  guard (Input.initType == ["| Type_Bits(n) -> eval_unknown_bits (to_integer loc (eval_expr loc env n))"] &&
    Input.initCall == ["let eval_unknown_bits (wd: Primops.bigint): value =",
                       "VBits (Primops.mkBits (Z.to_int wd) Z.zero)"])
  return .bits n 0

theorem initial_bound (n : Nat) : initial n = some (.bits n 0) := by rfl

def access (rows : List (Nat × String)) (b : Banks) (k : BitVec 2) : Option (String × BitVec 64) := do
  let p : Stmt := .seq (.decl (.bits 64) "r" (.lit (← initial 64)))
    (.seq (.onCase (.var "regime") (toArms rows)) (.ret (.var "r")))
  let s : Env := ⟨[[("regime",.bits 2 k.toNat)]],b.globals,[]⟩
  let .returned _ (.bits 64 v) := run standard s (.block p) | none
  return (← rows.lookup k.toNat,BitVec.ofNat 64 v)

def approved : List (Nat × String) := [(1,"SCTLR_EL1"),(2,"SCTLR_EL2"),(3,"SCTLR_EL3")]
theorem resolves : resolve Endian.levelBindings rows = some approved := by rfl

theorem access_all (b : Banks) (k : BitVec 2) : access approved b k =
    if k == 1 then some ("SCTLR_EL1",b.el1)
    else if k == 2 then some ("SCTLR_EL2",b.el2)
    else if k == 3 then some ("SCTLR_EL3",b.el3) else none := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 :=
    (by decide +kernel : ∀ t : BitVec 2, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) k
  rcases h with h | h | h | h <;> subst k
  · rfl
  · change some ("SCTLR_EL1",BitVec.ofNat 64 b.el1.toNat) = some ("SCTLR_EL1",b.el1)
    simp
  · change some ("SCTLR_EL2",BitVec.ofNat 64 b.el2.toNat) = some ("SCTLR_EL2",b.el2)
    simp
  · change some ("SCTLR_EL3",BitVec.ofNat 64 b.el3.toNat) = some ("SCTLR_EL3",b.el3)
    simp

noncomputable def controlling (field : String) (pstate : List (String × BitVec 2)) : Option (BitVec 2) := do
  let el ← pstate.lookup field
  let .level n ← BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.call»
    Platform.Configuration.userPE 12 .regime {el := el.toNat} | none
  guard (n < 4)
  return BitVec.ofNat 2 n

theorem controlling_EL0 : controlling "EL" [("EL",0)] = some 1 := by
  simp only [controlling,BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.call».corresponds]
  change (do let .level n ← Platform.Configuration.call Platform.Configuration.userPE 12 .regime {el := 0} | none
             guard (n < 4); return BitVec.ofNat 2 n) = some 1
  rw [Platform.Configuration.regimeEL0]
  rfl

theorem controlling_EL1 : controlling "EL" [("EL",1)] = some 1 := by
  simp only [controlling,BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.call».corresponds]
  rw [Platform.Configuration.call_cache]
  rfl

noncomputable def viaCurrent (b : Banks) (pstate : List (String × BitVec 2)) :=
  do let f ← currentField regimeText.val
     let k ← controlling f pstate
     let rs ← parseRows ctlText.val
     let levels ← Endian.readLevels Endian.elSource.val
     access (← resolve levels rs) b k

theorem user_reg (b : Banks) : viaCurrent b [("EL",0)] = some ("SCTLR_EL1",b.el1) := by
  simp only [viaCurrent,current_bound,rows_bound,Endian.levels_loaded,Option.bind_eq_bind,
    Option.bind_some,controlling_EL0,resolves,access_all]
  rfl

theorem kernel_reg (b : Banks) : viaCurrent b [("EL",1)] = some ("SCTLR_EL1",b.el1) := by
  simp only [viaCurrent,current_bound,rows_bound,Endian.levels_loaded,Option.bind_eq_bind,
    Option.bind_some,controlling_EL1,resolves,access_all]
  rfl

/-- Representative matching the two observed fields of the inherited PE. The
bank refinements above quantify over every word, including its other bits. -/
def userBanks : Banks :=
  ⟨BitVec.ofNat 64 (Platform.Configuration.userPE.e0e.toNat * 2^24 +
     Platform.Configuration.userPE.alignmentCheck.toNat * 2),0,0⟩

noncomputable def readField (b : Banks) (el : BitVec 2) (f : String) : Option Bool := do
  let (bank,w) ← viaCurrent b [("EL",el)]
  fieldBit (← layout) bank false w f

theorem user_field (b : Banks) (f : String) : readField b 0 f =
    fieldBit layoutTable "SCTLR_EL1" false b.el1 f := by
  rw [readField,user_reg,layout_checked]
  rfl

theorem kernel_field (b : Banks) (f : String) : readField b 1 f =
    fieldBit layoutTable "SCTLR_EL1" false b.el1 f := by
  rw [readField,kernel_reg,layout_checked]
  rfl

noncomputable def alignment : Bool := (readField userBanks 0 "A").getD false

theorem alignment_eq : alignment = Platform.Configuration.userPE.alignmentCheck := by
  rw [alignment,user_field]
  rfl

end AslClosure.Ports
