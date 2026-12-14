import AslClosure.WalkNesting
import AslClosure.WalkDispatch
import AslClosure.PhysicalBytes

namespace AslClosure.Ports.Tables.Loop
open BinaryLCM BinaryLCM.ASL Offside Reference

structure State where
  level : Nat
  top : Nat
  base : Address
  ns : Bool
  ap : BitVec 2
  xn : Bool
  pxn : Bool
  bottom : Option Nat := none
  index : Option Address := none
  address : Option Address := none
  nsAddress : Option Bool := none
  effective : Option Address := none
  effectiveVA : Option Address := none
  access : Option Read.Descriptor := none
  word : Option (BitVec 64) := none
  stop : Option Bool := none

def initial (s : Entry.Start) : State :=
  ⟨s.layout.level,s.base.top,s.base.address,s.base.ns,s.base.ap,s.base.xn,s.base.pxn,none,none,none,none,none,none,none,none,none⟩

def physicalIndex (va : Address) (hi lo shift : Nat) : Address :=
  BitVec.ofNat 64 ((va.toNat / 2^lo % 2^(hi+1-lo)) * 2^shift)

structure Services where
  stage2 : Option Bool
  nvEffect : Option Bool
  ptw : Nat → Option Read.Descriptor
  physical : Address → Bool → Read.Descriptor → Option (BitVec 64)

private def invalid (w : BitVec 64) (level : Nat) : Option Bool := do
  if !w.getLsbD 0 then return true
  if w.extractLsb' 0 2 != 1 then return false
  if level == 3 then return true
  none

private def conditions (s : Entry.Start) (x : Services) (ts : Tokens) (f : State) : Option Bool := do
  if ts == ["desc","<","0",">","=","=","'0'","|","|","(","desc","<","1",":","0",">","=","=","'01'","&","&","(",
    "level","=","=","3","|","|","(","HaveBlockBBM","(",")","&","&","IsBlockDescriptorNTBitValid","(",")",
    "&","&","desc","<","16",">","=","=","'1'",")",")",")"] then return ← invalid (← f.word) f.level
  if ts == ["(","outputsize","<","52","&","&","largegrain","&","&","!","IsZero","(","desc","<","15",":","12",">",")",")",
    "|","|","(","outputsize","<","48","&","&","!","IsZero","(","desc","<","47",":","outputsize",">",")",")"] then
    let w ← f.word
    let size := s.base.outputSize
    return (size < 52 && s.low.large && w.extractLsb' 12 4 != 0) ||
      (size < 48 && (w.extractLsb' size (48-size)).toNat != 0)
  match ts with
  | ["secondstage","|","|","!","HasS2Translation","(",")","|","|","(","HaveNV2Ext","(",")","&","&",
    "acctype","=","=","AccType_NV2REGISTER",")"] =>
    if ← x.stage2 then none else return true
  | ["reversedescriptors"] => return s.control.reverse
  | ["desc","<","1",":","0",">","=","=","'01'","|","|","level","=","=","3"] =>
    return (← f.word).extractLsb' 0 2 == 1 || f.level == 3
  | ["outputsize","=","=","52"] => return s.base.outputSize == 52
  | ["!","secondstage"] => return true
  | ["!","secondstage","&","&","!","hierattrsdisabled"] => return !s.low.hpd
  | ["apply_nvnv1_effect"] => x.nvEffect
  | ["!","singlepriv"] => return !s.control.singlePriv
  | ["!","apply_nvnv1_effect"] => return !(← x.nvEffect)
  | _ => none

private def ops (s : Entry.Start) (x : Services) (va : Address) (ts : Tokens) (f : State) :
    Option (Exit State Unit) := do
  match ts with
  | ["addrselectbottom","=","(","3","-","level",")","*","stride","+","grainsize"] =>
    return .next {f with bottom := some ((3-f.level)*s.layout.stride+s.layout.grain)}
  | ["bits","(","52",")","index","=","ZeroExtend","(","inputaddr","<","addrselecttop",":","addrselectbottom",">",":","'000'",")"] =>
    return .next {f with index := some (physicalIndex va f.top (← f.bottom) 3)}
  | ["descaddr.paddress.address","=","baseaddress","OR","index"] => return .next {f with address := some (f.base ||| (← f.index))}
  | ["descaddr.paddress.NS","=","if","secondstage","then","nswalk","else","ns_table"] =>
    return .next {f with nsAddress := some f.ns}
  | ["descaddr2","=","descaddr"] => return .next {f with effective := some (← f.address)}
  | ["descaddr2.vaddress","=","ZeroExtend","(","vaddress",")"] => return .next {f with effectiveVA := some va}
  | ["accdesc","=","CreateAccessDescriptorPTW","(","acctype",",","secondstage",",","s2fs1walk",",","level",")"] =>
    return .next {f with access := some (← x.ptw f.level)}
  | ["desc","=","_Mem","[","descaddr2",",","8",",","accdesc","]"] =>
    return .next {f with word := some (← x.physical (← f.effective) (← f.nsAddress) (← f.access))}
  | ["blocktranslate","=","TRUE"] => return .next {f with stop := some true}
  | ["baseaddress","=","ZeroExtend","(","desc","<","47",":","grainsize",">",":","Zeros","(","grainsize",")",")"] =>
    let n := s.layout.grain
    return .next {f with base := BitVec.ofNat 64 (((← f.word).extractLsb' n (48-n)).toNat*2^n)}
  | ["ns_table","=","ns_table","OR","desc","<","63",">"] => return .next {f with ns := f.ns || (← f.word).getLsbD 63}
  | ["ap_table","<","1",">","=","ap_table","<","1",">","OR","desc","<","62",">"] =>
    return .next {f with ap := f.ap ||| (if (← f.word).getLsbD 62 then 2 else 0)}
  | ["xn_table","=","xn_table","OR","desc","<","60",">"] => return .next {f with xn := f.xn || (← f.word).getLsbD 60}
  | ["pxn_table","=","pxn_table","OR","desc","<","59",">"] => return .next {f with pxn := f.pxn || (← f.word).getLsbD 59}
  | ["ap_table","<","0",">","=","ap_table","<","0",">","OR","desc","<","61",">"] =>
    return .next {f with ap := f.ap ||| (if (← f.word).getLsbD 61 then 1 else 0)}
  | ["level","=","level","+","1"] => return .next {f with level := f.level+1}
  | ["addrselecttop","=","addrselectbottom","-","1"] => return .next {f with top := (← f.bottom)-1}
  | ["blocktranslate","=","FALSE"] => return .next {f with stop := some false}
  | _ => none

def service (s : Entry.Start) (x : Services) (va : Address) : Service State Unit :=
  ⟨conditions s x,fun _ _ _ => none,ops s x va⟩

def step (s : Entry.Start) (x : Services) (va : Address) (f : State) : Option State := do
  let p ← Read.path .step
  let .next result ← p.run (service s x va) f | none
  return result

noncomputable def hardware (m : Memory) (access : Memory.Access) (s : Entry.Start) : Services where
  stage2 := Stage.hasStage2 access
  nvEffect := Read.nvEffect
  ptw := Read.descriptor access false false
  physical a ns d := do
    guard (s.low.attrs.normal && ns && d.ptw && !d.second && !d.s2fs1)
    return Tables.fetch m a

end AslClosure.Ports.Tables.Loop
