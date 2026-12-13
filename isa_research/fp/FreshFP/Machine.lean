import Std

namespace FreshFP

inductive Key where
  | reg (k : Nat) | vec (k : Nat) | byte (a : UInt64)
  deriving Repr

structure Caller where
  x : Nat → UInt64
  v : Nat → BitVec 128
  mem : UInt64 → UInt8
  sp : UInt64
  nzcv : BitVec 4
  fpcr : UInt32
  fpsr : UInt32

def Caller.get (s : Caller) : Key → Nat
  | .reg k => (s.x k).toNat
  | .vec k => (s.v k).toNat
  | .byte a => (s.mem a).toNat

/-- An unresolved read is serviced by the caller. A closed action depends on none. -/
inductive Action (α : Type) where
  | done (v : α) | fault | ask (k : Key) (resume : Nat → Action α)

def Action.chain (a : Action α) (f : α → Action β) : Action β :=
  match a with
  | .done v => f v | .fault => .fault | .ask k next => .ask k fun x => (next x).chain f

instance : Monad Action where
  pure := Action.done
  bind := Action.chain

def Action.run (s : Caller) : Action α → Option α
  | .done v => some v | .fault => none | .ask k next => (next (s.get k)).run s

def Action.closed : Action α → Option α
  | .done v => some v | _ => none

structure Image where
  textBase : UInt64
  text : Array UInt8
  dataBase : UInt64
  data : Array UInt8

structure Patch where
  pc : UInt64
  regs : List (Nat × UInt64) := []
  vecs : List (Nat × Nat) := []
  bytes : List (UInt64 × UInt8) := []
  deriving Repr, DecidableEq

def lookup [BEq κ] (k : κ) : List (κ × α) → Option α
  | [] => none
  | (j,v) :: rest => if k == j then some v else lookup k rest

def optional (k : Key) (v : Option Nat) : Action Nat :=
  match v with | some w => pure w | none => .ask k Action.done

def xread (s : Patch) (k : Nat) : Action UInt64 := do
  if k == 31 then return 0
  return (← optional (.reg k) ((lookup k s.regs).map UInt64.toNat)).toUInt64

def vread (s : Patch) (k : Nat) : Action Nat := optional (.vec k) (lookup k s.vecs)

def imageByte (im : Image) (a : UInt64) : Option UInt8 :=
  im.text[(a-im.textBase).toNat]? <|> im.data[(a-im.dataBase).toNat]?

def bread (im : Image) (s : Patch) (a : UInt64) : Action Nat :=
  optional (.byte a) (((lookup a s.bytes) <|> imageByte im a).map UInt8.toNat)

def readLE (im : Image) (s : Patch) (a : UInt64) : Nat → Action Nat
  | 0 => pure 0
  | n+1 => do
    let low ← readLE im s a n
    let byte ← bread im s (a+n.toUInt64)
    return low ||| (byte <<< (8*n))

def writeLE (s : Patch) (a : UInt64) (size val : Nat) : Patch :=
  {s with bytes := (List.range size).foldl (fun acc j =>
    (a+j.toUInt64,(val >>> (8*j)).toUInt8) :: acc) s.bytes}

def fld (w lo len : Nat) := (w >>> lo) % (2^len)
def signed (raw bits : Nat) : UInt64 :=
  if raw < 2^(bits-1) then raw.toUInt64 else raw.toUInt64 - (2^bits : Nat).toUInt64

def step (im : Image) (s : Patch) : Action Patch := do
  if s.pc.toNat % 4 != 0 then return ← .fault
  let w ← readLE im s s.pc 4
  let d := fld w 0 5
  let n := fld w 5 5
  let t := {s with pc := s.pc+4}
  let putX := fun (val : UInt64) => if d == 31 then t else {t with regs := (d,val)::t.regs}
  if w &&& 0x9f000000 == 0x90000000 then
    let pages := signed (4 * fld w 5 19 + fld w 29 2) 21
    return putX ((s.pc &&& 0xfffffffffffff000) + pages*4096)
  if w &&& 0xffc00000 == 0x3dc00000 || w &&& 0xffc00000 == 0xfd400000 then
    if n == 31 then return ← .fault
    let size := if w &&& 0xffc00000 == 0x3dc00000 then 16 else 8
    let addr := (← xread s n) + (fld w 10 12 * size).toUInt64
    let value ← readLE im s addr size
    return {t with vecs := (d,value)::t.vecs}
  if w &&& 0xffc00000 == 0xad000000 then
    if n == 31 then return ← .fault
    let addr := (← xread s n) + signed (fld w 15 7) 7 * 16
    let v ← vread s d
    let v2 ← vread s (fld w 10 5)
    return writeLE (writeLE t addr 16 v) (addr+16) 16 v2
  if w &&& 0xff800000 == 0xd2800000 || w &&& 0xff800000 == 0xf2800000 then
    let shift := (16*fld w 21 2).toUInt64
    let imm := (fld w 5 16).toUInt64 <<< shift
    let prior ← if w &&& 0xff800000 == 0xf2800000 then xread s d else pure 0
    return putX ((prior &&& ~~~((0xffff : UInt64) <<< shift)) ||| imm)
  if w &&& 0xffc00000 == 0xf9000000 then
    if n == 31 then return ← .fault
    let addr := (← xread s n) + (fld w 10 12 * 8).toUInt64
    return writeLE t addr 8 (← xread s d).toNat
  if w &&& 0xfffffc1f == 0xd65f0000 then
    return {t with pc := ← xread s n}
  .fault

def runTo (im : Image) (ret : UInt64) : Nat → Patch → Action Patch
  | 0, s => if s.pc == ret then pure s else .fault
  | n+1, s => if s.pc == ret then pure s else (step im s).chain (runTo im ret n)

def start (im : Image) (ret out : UInt64) : Patch := ⟨im.textBase, [(0,out),(30,ret)], [], []⟩

def postMem (im : Image) (p : Patch) (c : Caller) (a : UInt64) : UInt8 :=
  ((lookup a p.bytes) <|> (imageByte im a)).getD (c.mem a)

end FreshFP
