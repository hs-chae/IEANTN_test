import ISAIndependent.Lemmas

namespace FreshA64

/-- Stable identity translation and its EL0 permissions. The physical address width is 48. -/
structure FlatMap where
  executable : Word → Bool
  readable : Word → Bool
  writable : Word → Bool
  alignData : Bool

def permitted (perm : Word → Bool) (addr : Word) (n : Nat) : Bool :=
  decide (addr.toNat + n ≤ 2^48) && (List.range n).all (fun j => perm (addr + j.toUInt64))

def storePermitted (mapping : FlatMap) : Option (Word × Word) → Bool
  | none => true
  | some (a, _) =>
    (!mapping.alignData || a.toNat % 8 == 0) && permitted mapping.writable a 8

/-- Partial normal EL0 transition. A failed check gives no successful transition. -/
def stepIn (mapping : FlatMap) (s : State) : Option State := do
  if s.pc.toNat % 4 != 0 || !permitted mapping.executable s.pc 4 then none else
    let i ← decode (fetch s.mem s.pc)
    let e := eval i s.pc s.regs s.sp s.flags
    if storePermitted mapping e.store then some (applyEffect e s) else none

def runToIn (mapping : FlatMap) (stop : Word) : Nat → State → Option State
  | 0, s => if s.pc == stop then some s else none
  | n+1, s => if s.pc == stop then some s else (stepIn mapping s).bind (runToIn mapping stop n)

def read64In (mapping : FlatMap) (s : State) (a : Word) : Option Word :=
  if (!mapping.alignData || a.toNat % 8 == 0) && permitted mapping.readable a 8 then
    some (read64 s.mem a) else none

theorem stepIn_of_decode (p : FlatMap) (s : State) (i : Instr)
    (halign : s.pc.toNat % 4 = 0) (hfetch : permitted p.executable s.pc 4 = true)
    (hi : decode (fetch s.mem s.pc) = some i)
    (hstore : storePermitted p (eval i s.pc s.regs s.sp s.flags).store = true) :
    stepIn p s = some (exec i s) := by
  simp [stepIn, halign, hfetch, hi, exec, hstore]

end FreshA64
