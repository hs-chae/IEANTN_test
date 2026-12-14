import AslClosure.WalkFault

namespace AslClosure.Ports.Tables.Post
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 65000
set_option maxHeartbeats 18000000

def output (word va : Address) (bottom : Nat) : BitVec 48 :=
  BitVec.ofNat 48 ((word.extractLsb' bottom (48-bottom)).toNat * 2^bottom + (va.extractLsb' 0 bottom).toNat)

def outOfRange (size : Nat) (out : BitVec 48) : Bool :=
  size < 52 && ((out.setWidth 52).extractLsb' size (52-size)).toNat != 0

theorem output_48 : outOfRange 48 = fun _ => false := by
  funext out
  have hi : (out.setWidth 52).extractLsb' 48 4 = 0 := by bv_decide
  change (true && ((out.setWidth 52).extractLsb' 48 4).toNat != 0) = false
  rw [hi]
  rfl

structure Front where
  entries : Option Nat := none
  contig : Option Bool := none
  outputAddress : Option (BitVec 48) := none
  fault : Option Fault := none

def frontSvc (start : Entry.Start) (f : Loop.State) (va : Address) (checks : BitVec 48 → Bool)
    (fault : Nat → Option Fault) : Service Front Fault where
  condition ts x := do
    match ts with
    | ["level","<","firstblocklevel"] => return decide (f.level < start.layout.firstBlock)
    | ["largegrain"] => return start.low.large
    | ["midgrain"] => return start.low.mid
    | ["contiguousbitcheck","&","&","desc","<","52",">","=","=","'1'"] =>
      return (← x.contig) && (← f.word).getLsbD 52
    | ["outputsize","<","52","&","&","!","IsZero","(","outputaddress","<","51",":","outputsize",">",")"] =>
      return checks (← x.outputAddress)
    | ["desc","<","10",">","=","=","'0'"] => return !(← f.word).getLsbD 10
    | ["!","update_AF"] => return !start.control.updateAf
    | _ => none
  «matches» _ _ _ := none
  atom ts x := do
    match ts with
    | ["num_ch_entries","=",n] => return .next {x with entries := some (← Lexer.decimal n)}
    | ["contiguousbitcheck","=","inputsize","<","(","addrselectbottom","+","num_ch_entries",")"] =>
      return .next {x with contig := some (decide (start.low.inputSize < (← f.bottom)+(← x.entries)))}
    | ["outputaddress","=","ZeroExtend","(","desc","<","47",":","addrselectbottom",">",":",
       "inputaddr","<","addrselectbottom","-","1",":","0",">",")"] =>
      return .next {x with outputAddress := some (output (← f.word) va (← f.bottom))}
    | ["result.addrdesc.fault","=","AArch64.AccessFlagFault","(","ipaddress",",","s1_nonsecure",",","level",",",
       "acctype",",","iswrite",",","secondstage",",","s2fs1walk",")"] => return .next {x with fault := some (← fault f.level)}
    | ["return","result"] => return .returned x (← x.fault)
    | _ => none

def earlyEval (p : Code) (start : Entry.Start) (f : Loop.State) (va : Address)
    (checks : BitVec 48 → Bool) (fault : Nat → Option Fault) : Option Fault := do
  let .returned _ result ← p.run (frontSvc start f va checks fault) {} | none
  return result

def early (start : Entry.Start) (f : Loop.State) (va : Address) (mode : Memory.Access) (write : Bool) : Option Fault := do
  earlyEval (← path) start f va (outOfRange start.base.outputSize) (fun n => af n mode write false false)

end AslClosure.Ports.Tables.Post
