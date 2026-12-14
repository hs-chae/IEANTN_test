import AslClosure.WalkFront
import AslClosure.WalkNoFault
import AslClosure.WalkFlags

namespace AslClosure.Ports.Tables.Post
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

structure Record where
  address : Address
  perms : Stage.Permission.Bits
  attrs : Cache.Attrs
  ns : Bool
  gp : Bool
  nonGlobal : Bool
  contiguous : Bool
  cnp : Bool
  level : Nat
  blockSize : Nat
  domain : BitVec 4
  updateAddress : Address
  flags : Stage.WalkFlags.Fields
  status : Status

private structure Fields where
  front : Front := {}
  flags : Stage.WalkFlags.Fields
  updateAddress : Option Address := none
  xn : Option Bool := none
  pxn : Option Bool := none
  ap : Option (BitVec 3) := none
  contiguous : Option Bool := none
  nG : Option Bool := none
  sh : Option (BitVec 2) := none
  memattr : Option (BitVec 4) := none
  domain : Option (BitVec 4) := none
  level : Option Nat := none
  size : Option Nat := none
  finalXn : Option Bool := none
  finalPxn : Option Bool := none
  ap2 : Option Bool := none
  ap1 : Option Bool := none
  ap0 : Option Bool := none
  nonglobal : Option Bool := none
  guarded : Option Bool := none
  ns : Option Bool := none
  attrs : Option Cache.Attrs := none
  pa : Option Address := none
  status : Option Status := none
  finalContig : Option Bool := none
  cnp : Option Bool := none

def unknownDomain : Option (BitVec 4) := do
  guard (StageInput.unknownBits == "| Type_Bits(n) -> eval_unknown_bits (to_integer loc (eval_expr loc env n))")
  let .bits 4 v ← Ports.initial 4 | none
  return BitVec.ofNat 4 v

theorem domain_zero : unknownDomain = some 0 := by rfl

/-- The 2019 interpreter recursively initializes a record field of type bit
through its bits(1) typedef. Unassigned boolean update requests have a
different local initializer. -/
def localBit (name : String) : Option Bool := do
  guard ((FlagInputs.record.flatMap Lexer.lines).any (fun line => line.2 == ["bit",name,","]))
  guard (FlagInputs.localRecord.contains "mkrecord (List.map (fun (ty, f) -> (f, mk_uninitialized loc env ty)) fs)" &&
    FlagInputs.localRecord.contains "| Some ty' -> mk_uninitialized loc env ty'" &&
    FlagInputs.bitAlias == ["type bit = bits(1);"])
  let .bits 1 value ← Ports.initial 1 | none
  return value != 0

def localCnP := localBit "CnP"
def localGp := localBit "GP"

theorem local_gp_zero : localGp = some false := by decide +kernel

theorem local_cnp_zero : localCnP = some false := by decide +kernel

def permissionBits (b2 b1 b0 : Bool) : BitVec 3 :=
  BitVec.ofNat 3 ((if b2 then 4 else 0) + (if b1 then 2 else 0) + (if b0 then 1 else 0))

private def record (f : Fields) : Option Record := do
  return ⟨← f.pa,⟨permissionBits (← f.ap2) (← f.ap1) (← f.ap0),← f.finalXn,← f.finalPxn⟩,← f.attrs,
    ← f.ns,← f.guarded,← f.nonglobal,← f.finalContig,← f.cnp,← f.level,← f.size,← f.domain,
    ← f.updateAddress,f.flags,← f.status⟩

structure Calls where
  range : BitVec 48 → Bool
  fault : Nat → Option Fault
  nv : Option Bool
  secure : Option Bool
  common : Option Bool
  domain : Option (BitVec 4)
  attrs : BitVec 3 → BitVec 2 → Option Cache.Attrs
  ok : Option Status

private def finalCond (s : Entry.Start) (t : Loop.State) (va : Address) (c : Calls) (ts : Tokens) (f : Fields) : Option Bool := do
  match ts with
  | ["update_AP","&","&","desc","<","51",">","=","=","'1'"] => return s.control.updateAp && (← t.word).getLsbD 51
  | ["apply_nvnv1_effect"] => c.nv
  | ["!","secondstage"] => return true
  | ["!","singlepriv"] => return !s.control.singlePriv
  | ["IsSecure","(",")"] => c.secure
  | ["HaveCommonNotPrivateTransExt","(",")"] => c.common
  | _ => (frontSvc s t va c.range c.fault).condition ts f.front

private def finalAtom (s : Entry.Start) (t : Loop.State) (va : Address) (c : Calls) (ts : Tokens) (f : Fields) :
    Option (Exit Fields (Sum Fault Record)) := do
  match ts with
  | ["result.descupdate.descaddr","=","descaddr"] => return .next {f with updateAddress := some (← t.address)}
  | ["xn","=","desc","<","54",">"] => return .next {f with xn := some ((← t.word).getLsbD 54)}
  | ["pxn","=","desc","<","53",">"] => return .next {f with pxn := some ((← t.word).getLsbD 53)}
  | ["ap","=","desc","<","7",":","6",">",":","'1'"] => return .next {f with ap := some (((← t.word).extractLsb' 6 2) ++ (1#1))}
  | ["contiguousbit","=","desc","<","52",">"] => return .next {f with contiguous := some ((← t.word).getLsbD 52)}
  | ["nG","=","desc","<","11",">"] => return .next {f with nG := some ((← t.word).getLsbD 11)}
  | ["sh","=","desc","<","9",":","8",">"] => return .next {f with sh := some ((← t.word).extractLsb' 8 2)}
  | ["memattr","=","desc","<","5",":","2",">"] => return .next {f with memattr := some ((← t.word).extractLsb' 2 4)}
  | ["result.domain","=","bits","(","4",")","UNKNOWN"] => return .next {f with domain := some (← c.domain)}
  | ["result.level","=","level"] => return .next {f with level := some t.level}
  | ["result.blocksize","=","2","^","(","(","3","-","level",")","*","stride","+","grainsize",")"] =>
    return .next {f with size := some (2^((3-t.level)*s.layout.stride+s.layout.grain))}
  | ["result.perms.xn","=","xn","OR","xn_table"] => return .next {f with finalXn := some ((← f.xn) || t.xn)}
  | ["result.perms.ap","<","2",">","=","ap","<","2",">","OR","ap_table","<","1",">"] =>
    return .next {f with ap2 := some ((← f.ap).getLsbD 2 || t.ap.getLsbD 1)}
  | ["result.perms.ap","<","1",">","=","ap","<","1",">","AND","NOT","(","ap_table","<","0",">",")"] =>
    return .next {f with ap1 := some ((← f.ap).getLsbD 1 && !t.ap.getLsbD 0)}
  | ["result.perms.pxn","=","pxn","OR","pxn_table"] => return .next {f with finalPxn := some ((← f.pxn) || t.pxn)}
  | ["result.nG","=","nG"] => return .next {f with nonglobal := some (← f.nG)}
  | ["result.GP","=","desc","<","50",">"] => return .next {f with guarded := some ((← t.word).getLsbD 50)}
  | ["result.perms.ap","<","0",">","=","'1'"] => return .next {f with ap0 := some true}
  | ["result.addrdesc.memattrs","=","AArch64.S1AttrDecode","(","sh",",","memattr","<","2",":","0",">",",","acctype",")"] =>
    return .next {f with attrs := some (← c.attrs ((← f.memattr).extractLsb' 0 3) (← f.sh))}
  | ["result.addrdesc.paddress.NS","=","memattr","<","3",">","OR","ns_table"] =>
    return .next {f with ns := some ((← f.memattr).getLsbD 3 || t.ns)}
  | ["result.addrdesc.paddress.address","=","outputaddress"] => return .next {f with pa := some ((← f.front.outputAddress).setWidth 64)}
  | ["result.addrdesc.fault","=","AArch64.NoFault","(",")"] => return .next {f with status := some (← c.ok)}
  | ["result.contiguous","=","contiguousbit","=","=","'1'"] => return .next {f with finalContig := some (← f.contiguous)}
  | ["return","result"] =>
    if let some fault := f.front.fault then return .returned f (.inl fault)
    return .returned f (.inr (← record f))
  | _ =>
    let .next front ← (frontSvc s t va c.range c.fault).atom ts f.front | none
    return .next {f with front}

structure Tagged where
  value : Sum Fault Record
  requests : Stage.WalkFlags.Fields
  guarded : Option Bool
  cnp : Option Bool

/-- Retain the TLB record fields used after both normal and early returns. The
early branch returns before assigning GP or either descriptor-update flag. -/
def taggedResult (p : Code) (s : Entry.Start) (t : Loop.State) (va : Address) (c : Calls) (initial : Stage.WalkFlags.Fields) :
    Option Tagged := do
  let svc : Service Fields (Sum Fault Record) := ⟨finalCond s t va c,fun _ _ _ => none,finalAtom s t va c⟩
  let cnp ← localCnP
  let gp ← localGp
  let .returned f result ← p.run svc {flags := initial,cnp := some cnp,guarded := some gp} | none
  return ⟨result,f.flags,f.guarded,f.cnp⟩

def postResult (p : Code) (s : Entry.Start) (t : Loop.State) (va : Address) (c : Calls) (initial : Stage.WalkFlags.Fields) :=
  (taggedResult p s t va c initial).map Tagged.value

noncomputable def calls (s : Entry.Start) (mode : Memory.Access) (write : Bool) : Calls :=
  ⟨outOfRange s.base.outputSize,fun n => af n mode write false false,Read.nvEffect,Entry.Regime.secure,cnp,
    unknownDomain,Cache.decodeFor Cache.pe Cache.mairBanks mode,noFault ⟨.clear,0,.read,false,false,false⟩⟩

noncomputable def finish (s : Entry.Start) (t : Loop.State) (va : Address) (mode : Memory.Access) (write : Bool)
    (initial : Stage.WalkFlags.Fields) : Option (Sum Fault Record) := do
  postResult (← path) s t va (calls s mode write) initial

noncomputable def withLocals (s : Entry.Start) (t : Loop.State) (va : Address) (mode : Memory.Access) (wr : Bool)
    (flags : Stage.WalkFlags.Fields) : Option Tagged := do
  taggedResult (← path) s t va (calls s mode wr) flags

theorem finish_project (s : Entry.Start) (t : Loop.State) (va : Address) (mode : Memory.Access) (wr : Bool)
    (flags : Stage.WalkFlags.Fields) :
    finish s t va mode wr flags = (withLocals s t va mode wr flags).map Tagged.value := by
  rw [finish,withLocals,parsed]
  rfl

end AslClosure.Ports.Tables.Post
