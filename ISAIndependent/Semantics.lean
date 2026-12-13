import ISAIndependent.Decode

namespace FreshA64

private def negative (x : Word) : Bool := (x >>> 63) == 1

/-- AddWithCarry(x, NOT y, 1) specialized to subtraction. -/
def subFlags (x y : Word) : Flags :=
  let r := x - y
  ⟨negative r, r == 0, decide (y ≤ x), (negative x != negative y) && (negative x != negative r)⟩

def condHolds (cc : Nat) (f : Flags) : Bool :=
  let base := match cc / 2 with
    | 0 => f.z
    | 1 => f.c
    | 2 => f.n
    | 3 => f.v
    | 4 => f.c && !f.z
    | 5 => f.n == f.v
    | 6 => (f.n == f.v) && !f.z
    | _ => true
  if cc % 2 == 1 && cc != 15 then !base else base

def Effect.putX (e : Effect) (d : Nat) (val : Word) : Effect :=
  if d == 31 then e else { e with regWrite := some (d, val) }

def Effect.putBase (e : Effect) (d : Nat) (val : Word) : Effect :=
  if d == 31 then { e with spWrite := some val } else { e with regWrite := some (d, val) }

def eval (i : Instr) (pc : Word) (r : RegFile) (sp : Word) (f : Flags) : Effect :=
  let e : Effect := ⟨pc + 4, f, none, none, none⟩
  let x := getX r
  let base := getBase r sp
  match i with
  | .orr d n m => e.putX d (x n ||| x m)
  | .subsReg d n m => { e with flags := subFlags (x n) (x m) }.putX d (x n - x m)
  | .addImm d n k => e.putBase d (base n + k)
  | .subImm d n k => e.putBase d (base n - k)
  | .subsImm d n k => { e with flags := subFlags (base n) k }.putX d (base n - k)
  | .movWide d k => e.putX d k
  | .umulh d n m => e.putX d ((((x n).toNat * (x m).toNat) >>> 64).toUInt64)
  | .madd d n m a => e.putX d (x a + x n * x m)
  | .msub d n m a => e.putX d (x a - x n * x m)
  | .udiv d n m => e.putX d (if x m == 0 then 0 else x n / x m)
  | .bCond cc k => if condHolds cc f then { e with next := pc + k } else e
  | .cbz t k => if x t == 0 then { e with next := pc + k } else e
  | .b k => { e with next := pc + k }
  | .strReg t n m scaled =>
    { e with store := some (base n + (if scaled then x m <<< 3 else x m), x t) }
  | .ret n => { e with next := x n }

/-- Architectural little-endian byte at `offset` within a 64-bit datum. -/
def byteAt (v offset : Word) : UInt8 := (v >>> (offset * 8)).toUInt8

def write64 (mem : ByteMem) (addr val : Word) : ByteMem :=
  fun atAddr => let offset := atAddr - addr
                if offset.toNat < 8 then byteAt val offset else mem atAddr

def read64 (mem : ByteMem) (a : Word) : Word :=
  (mem a).toUInt64 ||| ((mem (a+1)).toUInt64 <<< 8) ||| ((mem (a+2)).toUInt64 <<< 16) |||
  ((mem (a+3)).toUInt64 <<< 24) ||| ((mem (a+4)).toUInt64 <<< 32) |||
  ((mem (a+5)).toUInt64 <<< 40) ||| ((mem (a+6)).toUInt64 <<< 48) |||
  ((mem (a+7)).toUInt64 <<< 56)

def fetch (mem : ByteMem) (a : Word) : UInt32 :=
  (mem a).toUInt32 ||| ((mem (a+1)).toUInt32 <<< 8) ||| ((mem (a+2)).toUInt32 <<< 16) |||
  ((mem (a+3)).toUInt32 <<< 24)

def writeReg (r : RegFile) (d : Nat) (val : Word) : RegFile := fun n =>
  if n == d then val else r n

def applyEffect (e : Effect) (s : State) : State := { s with
  pc := e.next, flags := e.flags
  regs := match e.regWrite with | none => s.regs | some (d, v) => writeReg s.regs d v
  sp := e.spWrite.getD s.sp
  mem := match e.store with | none => s.mem | some (a, v) => write64 s.mem a v }

def exec (i : Instr) (s : State) : State := applyEffect (eval i s.pc s.regs s.sp s.flags) s

def step (s : State) : Option State := do
  if s.pc.toNat % 4 != 0 then none else
    let i ← decode (fetch s.mem s.pc)
    return exec i s

/-- Stop is observed before the next fetch, including when fuel is zero. -/
def runTo (stop : Word) : Nat → State → Option State
  | 0, s => if s.pc == stop then some s else none
  | n+1, s => if s.pc == stop then some s else (step s).bind (runTo stop n)

end FreshA64
