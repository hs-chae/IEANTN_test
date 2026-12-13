import Arm64.Trusted.ISA.Semantics
import Lean

namespace ISACampaign.DM
open Arm64

private def parseHex (s : String) : Option Nat :=
  s.toList.foldlM (fun acc c => do
    let k := c.toNat
    let v ← if 48 ≤ k && k ≤ 57 then some (k-48)
      else if 97 ≤ k && k ≤ 102 then some (k-87) else none
    return 16*acc+v) 0

def value (seed n : Nat) : BitVec 64 :=
  if seed == 0 then BitVec.ofNat 64 (n+1) else ~~~(BitVec.ofNat 64 n)

def start (pc seed : Nat) (word : BitVec 32) (splitWX : Bool := false) : CpuState Unit Unit :=
  { regs := ⟨fun r => value seed r.toNat⟩
    sp := 0x430000, pc := BitVec.ofNat 64 pc
    pstate := PState.ofBits4 (if seed == 0 then 0 else 15)
    mem := Mem.ofFn (fun address =>
      let off := (address - BitVec.ofNat 64 pc).toNat
      if off < 4 then word.extractLsb' (off*8) 8 else 0xa5) (fun a =>
        let isCode := (a - BitVec.ofNat 64 pc).toNat < 4
        if splitWX then some ⟨true,!isCode,isCode⟩ else some ⟨true,true,true⟩)
    os := () }

private def flags (p : PState) := 8*p.n.toNat+4*p.z.toNat+2*p.c.toNat+p.v.toNat

def observe (s : CpuState Unit Unit) (addresses : List Nat) : String :=
  String.intercalate "\t" [toString s.pc.toNat,toString s.sp.toNat,toString (flags s.pstate),
    toString s.fpsr.toNat,((reprStr s.status).replace "\n" " "),
    String.intercalate "," ((List.range 31).map (fun r => toString ((s.regs.regs (BitVec.ofNat 5 r)).toNat))),
    String.intercalate "," ((List.range 32).map (fun r => toString ((s.vregs.regs (BitVec.ofNat 5 r)).toNat))),
    String.intercalate "," (addresses.map (fun a => toString (s.mem.read8 (BitVec.ofNat 64 a)).toNat))]

def rows (mode : String) (file : System.FilePath) : IO Unit := do
  let data ← IO.FS.readFile file
  if mode == "decode" then IO.println "word\tresult\tast"
  else IO.println "word\tsite\tseed\tpc\tsp\tnzcv\tfpsr\tstatus\tx0_to_x30\tq0_to_q31\tbytes_at_store_target"
  for row in (data.splitOn "\n").drop 1 do
    if row.isEmpty then continue
    let fields := row.splitOn "\t"
    let key := fields[0]!
    let some n := parseHex key | throw (IO.userError key)
    let decoded := decode (BitVec.ofNat 32 n)
    if mode == "decode" then
      let desc := decoded.map (fun i => (reprStr i).replace "\n" " ")
      IO.println (String.intercalate "\t" [key,if desc.isSome then "accepted" else "none",desc.getD ""])
    else
      let some i := decoded | if mode.startsWith "broad" then continue else throw (IO.userError s!"unexpected undecoded word {key}")
      let site := if mode.startsWith "broad" then 0 else fields[1]!.toNat!
      for seed in [0,1] do
        let x := start (0x400000+4*site) seed (BitVec.ofNat 32 n) (mode.endsWith "-split")
        let prog : CpuProgram Unit Unit := {}
        let some fetched := prog.fetchMem x.mem x.pc | throw (IO.userError s!"fetch failed {key}")
        unless fetched == i do throw (IO.userError s!"fetch/decode mismatch {key}")
        let target := (value seed 4 + ((value seed 0) <<< 3)).toNat
        let bytes := (List.range 8).map (target+·)
        IO.println (String.intercalate "\t" [key,toString site,toString seed,observe (execInstPure fetched x) bytes])

end ISACampaign.DM

def main (args : List String) : IO Unit := do
  let [mode,path] := args | throw (IO.userError "usage: DeepMindProbe MODE PATH")
  unless ["decode","states","broad","states-split","broad-split"].contains mode do throw (IO.userError s!"unknown mode {mode}")
  ISACampaign.DM.rows mode path
