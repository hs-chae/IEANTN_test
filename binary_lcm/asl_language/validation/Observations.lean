import ASL.Producer

open BinaryLCM BinaryLCM.ASL BinaryLCM.Reference

namespace BinaryLCM.LanguageValidation

def reader (mode : IntegerReader.Name) (w value : Nat) : Option Int := do
  let raw := match mode with | .uint => Inputs.uint | .sint => Inputs.sint
  let p ← IntegerReader.parse raw mode
  IntegerReader.runBlock (BitVec.ofNat (w+1) value) 0 p.body

def carry (w a b : Nat) (c : Bool) : Option Int := do
  let p ← Carry.parse Inputs.addWithCarry
  let (val,flags) := Carry.execute p (BitVec.ofNat (w+1) a) (BitVec.ofNat (w+1) b) c
  return (val.toNat * 16 + flags.toNat : Nat)

def condition (flags code : Nat) : Option Int := do
  let p ← Control.parse Source.conditionText
  let f := BitVec.ofNat 4 flags
  let v ← Control.execute p ⟨BitVec.ofNat 4 code, f.getLsbD 3, f.getLsbD 2, f.getLsbD 1, f.getLsbD 0⟩
  return v.toNat

def extend (f : String) (w n k : Nat) : Option Int := do
  let .bits _ v ← StaticHelpers.sourceCall f [.bits w n,.num k] | none
  return v

def rounded := Multiply.ratio

def blank : State :=
  ⟨0, fun _ => 0xaaaaaaaaaaaaaaaa#64, 0, ⟨false,true,false,true⟩,
   ⟨fun _ => 0xa5, fun _ => some ⟨true,true,false⟩⟩,
   fun _ => 0, 0, 0, false⟩

def registers (n w v : Nat) : Option Int := do
  let reg := BitVec.ofNat 5 n
  let t ← Platform.writeRegister blank reg w (BitVec.ofNat 64 v)
  let x ← Platform.readRegister t reg 64
  return x.toNat * 2^64 + (t.x reg).toNat

def shift (n : Nat) : Option Int := do
  let w ← ShiftZero.run (some (BitVec.ofNat 64 n)) "ShiftType_LSL" 0
  return w.toNat

/-- The full register/control interpreter is noncomputable via relational choice.
For this row use its proved comparison-side successor (CoreLanguage.sites_agree). -/
def orr (n : Nat) : Option Int :=
  let s := realize (blank.writeX 0 (BitVec.ofNat 64 n))
  some ((Arm64.execInstPure (instruction 0) s).regs.regs 8).toNat

def divide (a b : Nat) : Option Int := do
  let s := (blank.writeX 11 (BitVec.ofNat 64 a)).writeX 12 (BitVec.ofNat 64 b)
  let d ← ASL.decode (loadedWord 25).toNat
  let t ← Multiply.exec d (Local.frozenEnv 25) s
  return (t.readX 13).toNat

def store (slot value byte : Nat) : Option Int := do
  let s := ((blank.writeX 0 (BitVec.ofNat 64 slot)).writeX 4 0x420008).writeX 11 (BitVec.ofNat 64 value)
  let t ← Platform.runSTR (Local.frozenEnv 34) s
  return (t.mem.byte (0x420008 + BitVec.ofNat 64 (8*slot+byte))).toNat

/-- Pack the observed PC, X0–X30, SP, NZCV and the addressed output word
    injectively in fixed radices. Compare each site's generic DeepMind successor
    via the baseline's per-site source correspondence. -/
def siteState (i seed : Nat) : Option Int := do
  let flags := BitVec.ofNat 4 ([0,15,3,10][seed]?.getD 0)
  let x (j : Register) := if j = 30 then 0x410020#64
    else if i = 34 && j = 0 then BitVec.ofNat 64 seed
    else if i = 34 && j = 4 then 0x420008#64
    else BitVec.ofNat 64 (match seed with
      | 0 => 0 | 1 => 2^64-1 | 2 => 2^63 + 257*j.toNat | _ => j.toNat*0x0102030405060708 + 5)
  let entry := { blank with
    pc := 0x400000 + BitVec.ofNat 64 (4*i)
    x := x
    sp := 0x880008
    flags := ⟨flags.getLsbD 3,flags.getLsbD 2,flags.getLsbD 1,flags.getLsbD 0⟩}
  let t := project (Arm64.execInstPure (instruction i) (realize entry))
  let n := (List.range 31).foldl (fun acc j => acc*2^64 + (t.x (BitVec.ofNat 5 j)).toNat) t.pc.toNat
  let f := t.flags
  let nf := (((f.n.toNat*2 + f.z.toNat)*2 + f.c.toNat)*2 + f.v.toNat)
  let total := (n*2^64 + t.sp.toNat)*16 + nf
  return Int.ofNat (if i == 34 then total*2^64 + (t.mem.read64 (0x420008 + BitVec.ofNat 64 (8*seed))).toNat else total)

end BinaryLCM.LanguageValidation
