import AslClosure.WalkEntrySource
import AslClosure.TableImage
import ASL.PlatformConfiguration

namespace AslClosure.Ports.Tables.Entry
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 60000
set_option maxHeartbeats 14000000

structure Geometry where
  grain : Nat
  firstBlock : Nat
  stride : Nat
  level : Nat
  deriving DecidableEq, Repr

private structure GrainLocals where
  grain : Option Nat := none
  first : Option Nat := none
  stride : Option Nat := none
  level : Option Nat := none

private def grainSvc (large mid : Bool) (inputSize : Nat) : Service GrainLocals Unit where
  condition ts _ := match ts with
    | ["largegrain"] => some large
    | ["midgrain"] => some mid
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["grainsize","=",n] => return .next {f with grain := some (← Lexer.decimal n)}
    | ["firstblocklevel","=",n] => return .next {f with first := some (← Lexer.decimal n)}
    | ["stride","=","grainsize","-",n] => return .next {f with stride := some ((← f.grain) - (← Lexer.decimal n))}
    | ["level","=","4","-","(","1","+","(","(","inputsize","-","grainsize","-","1",")","DIV","stride",")",")"] =>
      return .next {f with level := some (4 - (1 + ((inputSize - (← f.grain) - 1) / (← f.stride))))}
    | _ => none

def geometry (large mid : Bool) (inputSize : Nat) : Option Geometry := do
  let p ← path .grain
  let .next f ← p.run (grainSvc large mid inputSize) {} | none
  return ⟨← f.grain,← f.first,← f.stride,← f.level⟩

theorem granule : geometry false false 25 = some ⟨12,1,9,2⟩ := by rw [geometry,parsed]; rfl

structure Base where
  outputSize : Nat
  alignment : Nat
  address : Address
  ns : Bool
  ap : BitVec 2
  xn : Bool
  pxn : Bool
  top : Nat
  deriving DecidableEq,Repr

private structure BaseLocals where
  size : Option Nat := none
  align : Option Nat := none
  base : Option Address := none
  ns : Option Bool := none
  ap : Option (BitVec 2) := none
  xn : Option Bool := none
  pxn : Option Bool := none
  top : Option Nat := none

private def baseSvc (ps : BitVec 3) (ttbr : Address) (maxPA inputSize : Nat) (g : Geometry)
    (secure : Bool) : Service BaseLocals Unit where
  condition ts f := do
    let size ← f.size
    match ts with
    | ["outputsize",">","PAMax","(",")"] => return decide (size > maxPA)
    | ["outputsize","<","48","&","&","!","IsZero","(","baseregister","<","47",":","outputsize",">",")"] =>
      return size < 48 && (ttbr.extractLsb' size (48-size)).toNat != 0
    | ["outputsize","=","=","52"] => return size == 52
    | _ => none
  «matches» selector pattern _ := do
    let ["ps"] := selector | none
    let [p] := pattern | none
    let (width,value) ← Lexer.literal p
    guard (width == 3)
    return ps.toNat == value
  atom ts f := do
    match ts with
    | ["outputsize","=",n] => return .next {f with size := some (← Lexer.decimal n)}
    | ["outputsize","=","PAMax","(",")"] => return .next {f with size := some maxPA}
    | ["baselowerbound","=","3","+","inputsize","-","(","(","3","-","level",")","*","stride","+","grainsize",")"] =>
      return .next {f with align := some (3 + inputSize - ((3-g.level)*g.stride+g.grain))}
    | ["baseaddress","=","ZeroExtend","(","baseregister","<","47",":","baselowerbound",">",":","Zeros","(","baselowerbound",")",")"] =>
      let low ← f.align
      return .next {f with base := some (BitVec.ofNat 64 ((ttbr.extractLsb' low (48-low)).toNat * 2^low))}
    | ["ns_table","=","if","lookupsecure","then","'0'","else","'1'"] => return .next {f with ns := some (!secure)}
    | ["ap_table","=","'00'"] => return .next {f with ap := some 0}
    | ["xn_table","=","'0'"] => return .next {f with xn := some false}
    | ["pxn_table","=","'0'"] => return .next {f with pxn := some false}
    | ["addrselecttop","=","inputsize","-","1"] => return .next {f with top := some (inputSize-1)}
    | _ => none

def tableBase (ps : BitVec 3) (ttbr : Address) (maxPA inputSize : Nat) (g : Geometry) (secure : Bool) : Option Base := do
  let p ← path .base
  let .next f ← p.run (baseSvc ps ttbr maxPA inputSize g secure) {} | none
  return ⟨← f.size,← f.align,← f.base,← f.ns,← f.ap,← f.xn,← f.pxn,← f.top⟩

theorem first_table (secure : Bool) : tableBase 5 root Platform.Configuration.userPE.paBits 25 ⟨12,1,9,2⟩ secure =
    some ⟨48,7,root,!secure,0,false,false,24⟩ := by
  rw [tableBase,parsed]
  rfl

end AslClosure.Ports.Tables.Entry
