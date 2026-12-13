import Arm64.Trusted.ISA.Semantics
namespace IEANTN.OriginalFP
open Arm64
abbrev S := CpuState Unit Unit

def readNat (b : ByteArray) (offset size : Nat) : Nat :=
  (List.range size).foldl (fun acc i => acc + ((b[offset+i]!).toNat <<< (8*i))) 0

structure Segment where
  base : Nat
  len : Nat
  offset : Nat
  fileLen : Nat
  flags : Nat

def segments (data : ByteArray) : List Segment := Id.run do
  let head := readNat data 32 8
  let stride := readNat data 54 2
  let mut loads := []
  for j in List.range (readNat data 56 2) do
    let h := head+j*stride
    if readNat data h 4 == 1 then
      loads := loads ++ [⟨readNat data (h+16) 8, readNat data (h+40) 8,
        readNat data (h+8) 8, readNat data (h+32) 8, readNat data (h+4) 4⟩]
  return loads

def initial (name : String) (data : ByteArray) : S :=
  let loads := segments data
  let locate := fun a : Nat => loads.find? fun p => p.base ≤ a && a < p.base+p.len
  let mem : Mem Unit := Mem.ofFn (fun addr =>
    match locate addr.toNat with
    | some p => let off := addr.toNat-p.base
                if off < p.fileLen then BitVec.ofNat 8 (data[p.offset+off]!).toNat else 0
    | none => 0) (fun addr => match locate addr.toNat with
      | some p => some ⟨p.flags.testBit 2, p.flags.testBit 1, p.flags.testBit 0⟩
      | none => some ⟨true,true,false⟩)
  let blank : S := {os:=(),mem:=mem}
  let sp : BitVec 64 := 0x700000
  match name with
  | "nu-folded" | "nu-fenv-strict" =>
    (blank.setPC 0x400000).writeReg64 Reg.lr 0x430010
  | "fftw-output" =>
    ((blank.setPC 0x400088).writeReg64 Reg.x0 0x440000).writeReg64 Reg.lr 0x430018
  | "fftw-process" => {blank with pc:=0x430000, sp:=0x701110}
  | "fftw-scalar" =>
    let a := sp+4208
    {((blank.setPC 0x400044).writeReg64 Reg.x0 a).writeReg64 Reg.lr 0x430018 with sp:=a}
  | _ =>
    let mem := mem.write64 (sp+4312) 0x450000
    let s : S := {blank with pc:=0x2109a0,sp,mem}
    (((((s.writeReg64 Reg.x0 (sp+3272)).writeReg64 Reg.x2 1032).writeReg64
      Reg.x19 (sp+144)).writeReg64 Reg.x21 (sp+3264)).writeReg64 Reg.x29 (sp+4304)).writeReg64 Reg.lr 0x2109a0

def loop (stop : Nat) (fuel : Nat) (s : S) : S × Nat × String := Id.run do
  let p : CpuProgram Unit Unit := {}
  let mut t := s
  for j in List.range fuel do
    if t.pc.toNat == stop then return (t,j,"stop")
    if t.status != .Running then return (t,j,(reprStr t.status).replace "\n" " ")
    let some op := p.fetchMem t.mem t.pc | return (t,j,"fetch/decode none")
    t := execInstPure op t
  return (t,fuel,"fuel")

/-- Stop on the four wrapper milestones and require successful original fetch/exec between them. -/
def process (s : S) : IO Unit := do
  let mut current := s
  let mut total := 0
  for (pc,expected) in [(0x430008,5411),(0x400044,5415),(0x430018,10810),(0x430028,10814)] do
    let (next,n,why) := loop pc 6000 current
    total := total+n
    unless why == "stop" && total == expected && next.fpsr == 16 do
      throw (IO.userError s!"process at {pc}: {why}, step={total}, FPSR={next.fpsr}")
    IO.println (String.intercalate "\t" ([total,pc,next.sp.toNat,
      (next.readReg64 .x0).toNat,(next.readReg64 .x1).toNat,(next.readReg64 .x2).toNat,
      (next.readReg64 .x8).toNat,(next.readReg64 .lr).toNat,next.fpsr.toNat].map toString))
    current := next
  unless current.readReg64 .x8 == 64 && current.readReg64 .x0 == 1 &&
      current.readReg64 .x1 == 0x701070 && current.readReg64 .x2 == 136 do
    throw (IO.userError "incorrect Linux write arguments")
  let words := (List.range 17).map fun i => current.mem.read64 (current.readReg64 .x1+BitVec.ofNat 64 (8*i))
  IO.println (String.intercalate "," (words.map (fun w => toString w.toNat)))

def go (name : String) (file : System.FilePath) : IO Unit := do
  let data ← IO.FS.readBinFile file
  let s := initial name data
  if name == "fftw-process" then return ← process s
  let stop := if name == "fftw-strict" then 0x210c1c else if name.startsWith "nu-" then 0x430010 else 0x430018
  let (t,steps,result) := loop stop 16000 s
  let words := if name.startsWith "nu-" then [t.readVReg64 0] else (List.range 17).map fun i =>
    if name == "fftw-strict" then
      if i == 0 then t.readVReg64 0 else t.mem.read64 (t.sp+BitVec.ofNat 64 (8+i*8))
    else t.mem.read64 (s.readReg64 Reg.x0+BitVec.ofNat 64 (i*8))
  IO.println (String.intercalate "\t" [name,result,toString steps,toString t.pc.toNat,
    toString t.fpsr.toNat,String.intercalate "," (words.map (fun w => toString w.toNat))])

end IEANTN.OriginalFP

def main (args : List String) : IO Unit := do
  let [name,file] := args | throw (IO.userError "expected image name and ELF path")
  IEANTN.OriginalFP.go name file
