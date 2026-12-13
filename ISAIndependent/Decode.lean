import ISAIndependent.Core

namespace FreshA64

private def fld (w : UInt32) (lo width : Nat) : Nat :=
  ((w >>> lo.toUInt32) &&& ((1 <<< width.toUInt32) - 1)).toNat

private def matchesBits (w mask tag : UInt32) : Bool := w &&& mask == tag

private def disp (raw width : Nat) : Word :=
  let bytes := (raw * 4).toUInt64
  if raw < 2 ^ (width-1) then bytes else bytes - (2 ^ (width+2) : Nat).toUInt64

/-- ARM A64 normal forms used by the ELF. Non-modeled encodings return none. -/
def decode (w : UInt32) : Option Instr := Id.run do
  let d := fld w 0 5
  let n := fld w 5 5
  let m := fld w 16 5
  let a := fld w 10 5
  let imm := ((fld w 10 12) <<< (12 * fld w 22 1)).toUInt64
  if matchesBits w 0xffe0fc00 0xaa000000 then return some (.orr d n m)
  if matchesBits w 0xffe0fc00 0xeb000000 then return some (.subsReg d n m)
  if matchesBits w 0xff800000 0x91000000 then return some (.addImm d n imm)
  if matchesBits w 0xff800000 0xd1000000 then return some (.subImm d n imm)
  if matchesBits w 0xff800000 0xf1000000 then return some (.subsImm d n imm)
  let wide := ((fld w 5 16) <<< (16 * fld w 21 2)).toUInt64
  if matchesBits w 0xff800000 0x92800000 then return some (.movWide d (~~~wide))
  if matchesBits w 0xffc00000 0x52800000 then return some (.movWide d wide)
  if matchesBits w 0xffe0fc00 0x9bc07c00 then return some (.umulh d n m)
  if matchesBits w 0xffe08000 0x9b000000 then return some (.madd d n m a)
  if matchesBits w 0xffe08000 0x9b008000 then return some (.msub d n m a)
  if matchesBits w 0xffe0fc00 0x9ac00800 then return some (.udiv d n m)
  if matchesBits w 0xff000010 0x54000000 then
    return some (.bCond (fld w 0 4) (disp (fld w 5 19) 19))
  if matchesBits w 0xff000000 0xb4000000 then return some (.cbz d (disp (fld w 5 19) 19))
  if matchesBits w 0xfc000000 0x14000000 then return some (.b (disp (fld w 0 26) 26))
  if matchesBits w 0xffe0ec00 0xf8206800 && n != 31 then
    return some (.strReg d n m (fld w 12 1 == 1))
  if matchesBits w 0xfffffc1f 0xd65f0000 then return some (.ret n)
  return none

end FreshA64
