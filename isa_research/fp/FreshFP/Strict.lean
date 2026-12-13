import FreshFP.Binary64
import FreshFP.StrictImage

namespace FreshFP.Strict

open Float64

inductive Op where
  | bin (op : BinOp) (d n m : Nat) | cmp (n m : Nat) | select (d n m cond : Nat)
  | adr (d : Nat) (offset : UInt64) | load (d n : Nat) (offset : UInt64)
  | setX (d : Nat) (word : UInt64) | keepX (d : Nat) (imm mask : UInt64)
  | setV (d : Nat) (word : UInt64) | copyX (d n : Nat)
  | branch (cond : Nat) (offset : UInt64) | ret (n : Nat)
  deriving Repr, DecidableEq

def expandImm (raw : Nat) : UInt64 :=
  let exponent := (if fld raw 6 1 == 0 then 1024 else 1020) + fld raw 4 2
  (fld raw 7 1 * 2^63 + exponent*2^52 + fld raw 0 4*2^48).toUInt64

def decode (w : Nat) : Option Op := Id.run do
  let tag := w &&& 0xffe0fc00
  let d := fld w 0 5
  let n := fld w 5 5
  let m := fld w 16 5
  if tag == 0x1e602800 then return some (.bin .add d n m)
  if tag == 0x1e603800 then return some (.bin .sub d n m)
  if tag == 0x1e600800 then return some (.bin .mul d n m)
  if tag == 0x1e601800 then return some (.bin .div d n m)
  if w &&& 0xffe0fc1f == 0x1e602010 then return some (.cmp n m)
  if w &&& 0xffe00c00 == 0x1e600c00 then return some (.select d n m (fld w 12 4))
  if w &&& 0xffe01fe0 == 0x1e601000 then return some (.setV d (expandImm (fld w 13 8)))
  if w &&& 0xffffffe0 == 0x2f00e400 then return some (.setV d 0)
  if w &&& 0xfffffc00 == 0x9e670000 then return some (.copyX d n)
  if w &&& 0x9f000000 == 0x90000000 then
    return some (.adr d (signed (4*fld w 5 19 + fld w 29 2) 21 * 4096))
  if w &&& 0xffc00000 == 0xfd400000 && n != 31 then
    return some (.load d n (8*fld w 10 12).toUInt64)
  let imm := (fld w 5 16).toUInt64 <<< (16*fld w 21 2).toUInt64
  if w &&& 0xff800000 == 0xd2800000 then return some (.setX d imm)
  if w &&& 0xff800000 == 0xf2800000 then
    return some (.keepX d imm (~~~((0xffff : UInt64) <<< (16*fld w 21 2).toUInt64)))
  if w &&& 0xff000010 == 0x54000000 then
    return some (.branch (fld w 0 4) (signed (fld w 5 19) 19 * 4))
  if w &&& 0xfffffc1f == 0xd65f0000 then return some (.ret n)
  return none

def read (im : Image) (addr : UInt64) : Nat → Option Nat
  | 0 => some 0
  | k+1 => do
    let low ← read im addr k
    let b ← imageByte im (addr+k.toUInt64)
    return low ||| (b.toNat <<< (8*k))

def table (im : Image) : Array (Option Op) :=
  (Array.range (im.text.size/4)).map fun i =>
    (read im (im.textBase+(4*i).toUInt64) 4).bind decode

structure State where
  pc : UInt64
  x : Array UInt64
  v : Array UInt64
  flags : Nat
  fpsr : Nat
  deriving Repr, DecidableEq, BEq

def hasCond (cond nzcv : Nat) : Option Bool :=
  if cond == 4 then some (nzcv &&& 8 != 0)
  else if cond == 9 then some (nzcv &&& 2 == 0 || nzcv &&& 4 != 0)
  else none

def tick (im : Image) (ops : Array (Option Op)) (s : State) : Option State := do
  if s.pc.toNat % 4 != 0 then none else
  let i ← ops[(s.pc-im.textBase).toNat/4]?.join
  let t := {s with pc := s.pc+4}
  let wrX := fun (d : Nat) (v : UInt64) => if d == 31 then t else {t with x := t.x.set! d v}
  let rdX := fun (n : Nat) => if n == 31 then 0 else s.x[n]!
  match i with
  | .bin op d n m =>
    let (res,inexact) ← operate op s.v[n]! s.v[m]!
    return {t with v := t.v.set! d res, fpsr := s.fpsr ||| (if inexact then 16 else 0)}
  | .cmp n m => return {t with flags := ← Float64.compare s.v[n]! s.v[m]!}
  | .select d n m c =>
    let ok ← hasCond c s.flags
    return {t with v := t.v.set! d (if ok then s.v[n]! else s.v[m]!)}
  | .adr d off => return wrX d ((s.pc &&& 0xfffffffffffff000) + off)
  | .load d n off =>
    let b ← read im (rdX n + off) 8
    return {t with v := t.v.set! d b.toUInt64}
  | .setX d w => return wrX d w
  | .keepX d w mask => return wrX d ((rdX d &&& mask) ||| w)
  | .setV d w => return {t with v := t.v.set! d w}
  | .copyX d n => return {t with v := t.v.set! d (rdX n)}
  | .branch c off =>
    let taken ← hasCond c s.flags
    return if taken then {t with pc := s.pc+off} else t
  | .ret n => return {t with pc := rdX n}

def trace (im : Image) (ops : Array (Option Op)) : Nat → State → Option State
  | 0, s => some s
  | k+1, s => (tick im ops s).bind (trace im ops k)

def entry (im : Image) (lr : UInt64) : State :=
  ⟨im.textBase,(Array.replicate 32 0).set! 30 lr,Array.replicate 32 0,0,0⟩

def nuOps := table strictNu
def nuStart := entry strictNu 0x430010

end FreshFP.Strict
