import Std

namespace FreshFP.Float64

/-- A finite normal dyadic or signed zero. The significand carries no sign. -/
structure Dyad where
  negative : Bool
  sig : Nat
  exp : Int
  deriving Repr, DecidableEq

def unpack (w : UInt64) : Option Dyad :=
  let n := w.toNat
  let b := n / (2^63) != 0
  let e : Nat := (n / (2^52)) % 2048
  let f := n % (2^52)
  if e == 2047 then none
  else if e == 0 then if f == 0 then some ⟨b,0,0⟩ else none
  else some ⟨b, 2^52+f, (e:Int)-1075⟩

private def scaleFraction (n d : Nat) (k : Int) : Nat × Nat :=
  if k ≥ 0 then (n <<< k.toNat,d) else (n,d <<< (-k).toNat)

/-- For finite nonzero exact n/d·2^e, compare adjacent significands. Reject
unsupported nonnormal rounded magnitudes. FPCR is RN, FZ=DN=0, traps disabled. -/
def round (neg : Bool) (n d : Nat) (e : Int) : Option (UInt64 × Bool) := Id.run do
  let sign := if neg then 2^63 else 0
  if d == 0 then return none
  if n == 0 then return some (sign.toUInt64,false)
  let k := (n.log2 : Int) - d.log2
  let (l,r) := scaleFraction n d (-k)
  let lead := e + k - (if l < r then 1 else 0)
  if lead < -1022 || lead > 1023 then return none
  let (a,b) := scaleFraction n d (e-lead+52)
  let q := a / b
  let rem := a % b
  let rounded := q + (if 2*rem > b || (2*rem == b && q%2 == 1) then 1 else 0)
  let carry := rounded == 2^53
  let field := lead+1023+(if carry then 1 else 0)
  if field ≥ 2047 then return none
  let frac := (if carry then rounded/2 else rounded) - 2^52
  return some ((sign + field.toNat*2^52 + frac).toUInt64,rem != 0)

inductive BinOp | add | sub | mul | div deriving Repr, DecidableEq, BEq

def operate (op : BinOp) (x y : UInt64) : Option (UInt64 × Bool) := do
  let a ← unpack x
  let b ← unpack y
  if op == .mul then return ← round (a.negative != b.negative) (a.sig*b.sig) 1 (a.exp+b.exp)
  if op == .div then return ← round (a.negative != b.negative) a.sig b.sig (a.exp-b.exp)
  let bn := b.negative != (op == .sub)
  let e := min a.exp b.exp
  let ax := (a.sig <<< (a.exp-e).toNat : Nat)
  let bx := (b.sig <<< (b.exp-e).toNat : Nat)
  let sum := (if a.negative then -(ax:Int) else (ax:Int)) + (if bn then -(bx:Int) else (bx:Int))
  let neg := if sum == 0 then a.negative && bn else decide (sum < 0)
  round neg sum.natAbs 1 e

def compare (x y : UInt64) : Option Nat := do
  let a ← unpack x
  let b ← unpack y
  if x == y || (a.sig == 0 && b.sig == 0) then return 6
  let less := if a.negative != b.negative then a.negative
    else if a.negative then decide (x > y) else decide (x < y)
  return if less then 8 else 2

end FreshFP.Float64
