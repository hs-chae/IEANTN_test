import FreshFP.Strict
import FreshFP.FFTImage

namespace FreshFP.FFTCore
open Strict Float64
abbrev W := UInt64

inductive Bank | x | d | q deriving Repr, DecidableEq, BEq
inductive Mode | offset | pre | post deriving Repr, DecidableEq, BEq
inductive Offset | imm (v : W) | scaled (m : Nat) deriving Repr, DecidableEq
inductive Alu | add | sub | subs | mask | shl deriving Repr, DecidableEq, BEq
inductive Instr where
  | alu (op : Alu) (d n : Nat) (operand : Sum W Nat) (base : Bool)
  | madd (d n m a : Nat) | mov (d n : Nat) (word32 : Bool)
  | wide (d : Nat) (value mask : W) | adr (d : Nat) (off : W) (page : Bool)
  | jump (cond : Option Nat) (link : Bool) (off : W) | ret (n : Nat) | nop
  | mem (load : Bool) (bank : Bank) (d : Nat) (second : Option Nat) (n : Nat)
        (off : Offset) (mode : Mode)
  | bin (op : BinOp) (d n m : Nat) (doubleLane : Bool)
  | zero (d : Nat) | dup (d n : Nat) | insertHi (d n : Nat) | interleave (load : Bool) (d n : Nat)
  | xToD (d n : Nat) | dToX (d n : Nat)
  deriving Repr, DecidableEq

def decode (w : Nat) : Option Instr := Id.run do
  let d := fld w 0 5
  let n := fld w 5 5
  let m := fld w 16 5
  let a := fld w 10 5
  let opc := w &&& 0xffc00000
  let mask3 := w &&& 0xffe0fc00
  if mask3 == 0x1e602800 || mask3 == 0x1e603800 || mask3 == 0x1e600800 then
    return some (.bin (if mask3 == 0x1e602800 then .add else if mask3 == 0x1e603800 then .sub else .mul) d n m false)
  if mask3 == 0x6e60dc00 || mask3 == 0x4e60d400 then
    return some (.bin (if mask3 == 0x6e60dc00 then .mul else .add) d n m true)
  if w &&& 0xffffffe0 == 0x6f00e400 then return some (.zero d)
  if w &&& 0xfffffc00 == 0x4e080c00 then return some (.dup d n)
  if w &&& 0xfffffc00 == 0x4d408400 then return some (.insertHi d n)
  if w &&& 0xfffffc00 == 0x4c408c00 then return some (.interleave true d n)
  if w &&& 0xfffffc00 == 0x4c008c00 then return some (.interleave false d n)
  if w &&& 0xfffffc00 == 0x9e670000 then return some (.xToD d n)
  if w &&& 0xfffffc00 == 0x9e660000 then return some (.dToX d n)
  if w == 0xd503201f then return some .nop
  if w &&& 0xfffffc1f == 0xd65f0000 then return some (.ret n)
  if w &&& 0x9f000000 == 0x90000000 || w &&& 0x9f000000 == 0x10000000 then
    let page := fld w 31 1 == 1
    let off := signed (4*fld w 5 19 + fld w 29 2) 21
    return some (.adr d (if page then off*4096 else off) page)
  if w &&& 0x7c000000 == 0x14000000 then
    return some (.jump none (fld w 31 1 == 1) (signed (fld w 0 26) 26 * 4))
  if w &&& 0xff000010 == 0x54000000 then
    return some (.jump (some (fld w 0 4)) false (signed (fld w 5 19) 19 * 4))
  let top := w &&& 0xff800000
  if top == 0x91000000 || top == 0xd1000000 || top == 0xf1000000 then
    let op : Alu := if top == 0x91000000 then .add else if top == 0xd1000000 then .sub else .subs
    return some (.alu op d n (.inl ((fld w 10 12) <<< (12*fld w 22 1)).toUInt64) true)
  if mask3 == 0x8b000000 || mask3 == 0xeb000000 then
    return some (.alu (if mask3 == 0x8b000000 then .add else .subs) d n (.inr m) false)
  if w &&& 0xffe08000 == 0x9b000000 then return some (.madd d n m a)
  if w &&& 0xfffffc00 == 0xd37df000 then return some (.alu .shl d n (.inl 3) false)
  if w &&& 0xfffffc00 == 0x9240f800 then return some (.alu .mask d n (.inl 0x7fffffffffffffff) false)
  if w &&& 0xffe0ffe0 == 0xaa0003e0 || w &&& 0xffe0ffe0 == 0x2a0003e0 then
    return some (.mov d m (fld w 31 1 == 0))
  if top == 0xd2800000 || top == 0xf2800000 || top == 0x92800000 || top == 0x52800000 then
    let sh := (16*fld w 21 2).toUInt64
    let val := (fld w 5 16).toUInt64 <<< sh
    let mask : W := if top == 0xf2800000 then ~~~((0xffff:W) <<< sh) else 0
    return some (.wide d (if top == 0x92800000 then ~~~val else val) mask)
  if [0xf9400000,0xf9000000,0xfd400000,0xfd000000,0x3dc00000].contains opc then
    let bank : Bank := if opc == 0x3dc00000 then .q else if fld w 26 1 == 1 then .d else .x
    let bytes := if bank == .q then 16 else 8
    return some (.mem (fld w 22 1 == 1) bank d none n (.imm (bytes*fld w 10 12).toUInt64) .offset)
  if mask3 == 0xfc207800 || mask3 == 0xfc607800 then
    return some (.mem (fld w 22 1 == 1) .d d none n (.scaled m) .offset)
  if w &&& 0xffe00c00 == 0xfc000c00 || w &&& 0xffe00c00 == 0xfc400400 then
    return some (.mem (fld w 22 1 == 1) .d d none n (.imm (signed (fld w 12 9) 9))
      (if fld w 10 2 == 3 then .pre else .post))
  if [0xa9000000,0xa9400000,0xa9800000,0xa8c00000,0x6d000000,0x6d400000,0xad000000].contains opc then
    let b : Bank := if fld w 26 1 == 0 then .x else if fld w 30 2 == 2 then .q else .d
    let bytes : W := if b == .q then 16 else 8
    let mode : Mode := if fld w 23 2 == 3 then .pre else if fld w 23 2 == 1 then .post else .offset
    return some (.mem (fld w 22 1 == 1) b d (some a) n (.imm (signed (fld w 15 7) 7 * bytes)) mode)
  return none

abbrev stackBase : W := 0x6fff00
abbrev initialSP : W := 0x700000
abbrev firstPC : W := 0x2109a0
abbrev finishedPC : W := 0x210c1c

structure S where
  pc : W
  x : Array W
  lo : Array W
  hi : Array W
  mem : Array W
  flags : Nat
  fpsr : Nat
  deriving Repr, DecidableEq

def beginState : S :=
  let x := ((Array.replicate 32 0).set! 31 initialSP).set! 21 (initialSP+3264)
  ⟨firstPC,x.set! 19 (initialSP+144),Array.replicate 32 0,Array.replicate 32 0,
    Array.replicate 576 0,0,0⟩

structure Layout where
  im : Image
  got : UInt64
  bytes : Array UInt8

def chunks : List UInt8 → List (Option Instr)
  | a::b::c::d::rest =>
    decode (a.toNat ||| (b.toNat <<< 8) ||| (c.toNat <<< 16) ||| (d.toNat <<< 24)) :: chunks rest
  | _ => []

def table (l : Layout) : Array (Option Instr) := (chunks l.im.text.toList).toArray

def getMemIn (l : Layout) (s : S) (a : W) : Option W :=
  if a.toNat % 8 != 0 then none else
  s.mem[(a-stackBase).toNat/8]? <|> (Strict.read l.im a 8).map Nat.toUInt64 <|>
    (List.range 8).foldlM (fun acc i => do
      return acc ||| ((← l.bytes[(a-l.got).toNat+i]?).toUInt64 <<< (8*i).toUInt64)) 0

def putMem (s : S) (a v : W) : Option S :=
  let i := (a-stackBase).toNat/8
  if a.toNat % 8 != 0 || i ≥ s.mem.size then none else some {s with mem := s.mem.set! i v}

def xr (s : S) (k : Nat) := if k == 31 then (0:W) else s.x[k]!
def xw (s : S) (k : Nat) (v : W) := if k == 31 then s else {s with x := s.x.set! k v}
def vw (s : S) (d : Nat) (v : W) (h : W := 0) :=
  {s with lo := s.lo.set! d v, hi := s.hi.set! d h}

def memory (l : Layout) (s : S) (a : W) (d : Nat) (load : Bool) (b : Bank) : Option S := do
  if load then
    let val ← getMemIn l s a
    if b == .x then return xw s d val
    return vw s d val (← if b == .q then getMemIn l s (a+8) else some 0)
  let t ← putMem s a (if b == .x then xr s d else s.lo[d]!)
  if b == .q then putMem t (a+8) s.hi[d]! else return t

def cond (cc nzcv : Nat) : Option Bool := Id.run do
  let n := nzcv &&& 8 != 0
  let z := nzcv &&& 4 != 0
  let c := nzcv &&& 2 != 0
  let v := nzcv &&& 1 != 0
  return match cc with
    | 1 => some (!z) | 8 => some (c && !z) | 11 => some (n != v) | 13 => some (z || n != v)
    | _ => none

def cmpFlags (x y : W) : Nat :=
  let r := x-y
  let neg := fun (a:W) => a.toNat ≥ 2^63
  (if neg r then 8 else 0) + (if r==0 then 4 else 0) + (if y ≤ x then 2 else 0) +
    (if (decide (neg x) != decide (neg y)) && (decide (neg x) != decide (neg r)) then 1 else 0)

def tickIn (l : Layout) (ops : Array (Option Instr)) (s : S) : Option S := do
  if s.pc.toNat % 4 != 0 then none else
  let op ← ops[(s.pc-l.im.textBase).toNat/4]?.join
  let t := {s with pc := s.pc+4}
  match op with
  | .mem load bank d second n off mode =>
    let base := s.x[n]!
    let disp := match off with | .imm v => v | .scaled k => xr s k <<< 3
    let a := if mode == .post then base else base+disp
    let u ← memory l t a d load bank
    let v ← match second with | none => some u | some m => memory l u (a + if bank == .q then 16 else 8) m load bank
    return if mode == .offset then v else {v with x := v.x.set! n (base+disp)}
  | .bin op d n m both =>
    let (lo,lx) ← operate op s.lo[n]! s.lo[m]!
    let (hi,hx) ← if both then operate op s.hi[n]! s.hi[m]! else some (0,false)
    return {vw t d lo hi with fpsr := s.fpsr ||| (if lx || hx then 16 else 0)}
  | .alu op d n rhs base =>
    let a := if base then s.x[n]! else xr s n
    let b := match rhs with | .inl v => v | .inr k => xr s k
    let val := match op with | .add => a+b | .sub | .subs => a-b | .mask => a &&& b | .shl => a <<< b
    let u := if base && op != .subs then {t with x := t.x.set! d val} else xw t d val
    return if op == .subs then {u with flags := cmpFlags a b} else u
  | .madd d n m a => return xw t d (xr s a + xr s n * xr s m)
  | .mov d n w => return xw t d (if w then (xr s n).toUInt32.toUInt64 else xr s n)
  | .wide d w mask => return xw t d ((xr s d &&& mask) ||| w)
  | .adr d off page => return xw t d ((if page then s.pc &&& 0xfffffffffffff000 else s.pc)+off)
  | .jump cc link off =>
    let take ← match cc with | none => some true | some c => cond c s.flags
    let u := if link then xw t 30 t.pc else t
    return if take then {u with pc := s.pc+off} else u
  | .ret n => return {t with pc := xr s n}
  | .nop => return t
  | .zero d => return vw t d 0
  | .dup d n => return vw t d (xr s n) (xr s n)
  | .insertHi d n => return vw t d s.lo[d]! (← getMemIn l s s.x[n]!)
  | .interleave load d n =>
    let a := s.x[n]!
    let e := (d+1)%32
    if load then
      let u := vw t d (← getMemIn l s a) (← getMemIn l s (a+16))
      return vw u e (← getMemIn l s (a+8)) (← getMemIn l s (a+24))
    let u ← putMem t a s.lo[d]!
    let u ← putMem u (a+8) s.lo[e]!
    let u ← putMem u (a+16) s.hi[d]!
    putMem u (a+24) s.hi[e]!
  | .xToD d n => return vw t d (xr s n)
  | .dToX d n => return xw t d s.lo[n]!

def traceIn (l : Layout) (ops : Array (Option Instr)) : Nat → S → Option S
  | 0,s => some s
  | k+1,s => (tickIn l ops s).bind (traceIn l ops k)

def vectorLayout : Layout := ⟨fftProgram,gotBase,gotBytes⟩

abbrev sourceTable := table vectorLayout
abbrev tick := tickIn vectorLayout
abbrev trace := traceIn vectorLayout
abbrev getMem := getMemIn vectorLayout

def coeff (s : S) (i : Nat) : Option W :=
  if i == 0 then some s.lo[0]! else getMem s (s.x[31]! + (8+8*i).toUInt64)

end FreshFP.FFTCore
