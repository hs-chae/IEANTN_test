/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Fast

namespace BinaryLCM

theorem Trace.append {s t u a b} (h : Trace s a t) (k : Trace t b u) :
    Trace s (a ++ b) u := by
  induction h with
  | done => exact k
  | step h _ ih => simpa [List.append_assoc] using Trace.step h (ih k)

/-- A small straight-line replay checks every PC and records the single STR exactly. -/
def walk : Nat → Fast → Option (Fast × List Store)
  | 0, s => some (s, [])
  | n+1, s =>
    if s.pc < 41 ∧ s.arithmeticOK = true then do
      let (t, log) ← walk n s.next
      return (t, s.emit.toList ++ log)
    else none

theorem walk_sound {n s t l} (h : walk n s = some (t,l)) : Trace s l t := by
  induction n generalizing s t l with
  | zero => simp [walk] at h; obtain ⟨rfl, rfl⟩ := h; exact .done _
  | succ n ih =>
    simp only [walk] at h
    split at h
    next hpc =>
      cases he : walk n s.next with
      | none => simp [he] at h
      | some pair =>
        rcases pair with ⟨u, w⟩
        simp [he] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .step hpc (ih he)
    next => contradiction

/-- Condition for a complete back edge 21 → 21 in the divisor loop.
    The subtraction, increment and quotients are unsigned 64-bit operations. -/
def continues (p d : Word) : Bool :=
  let e := d + 1
  let q := p / e
  ((d != 0) && decide (d.toNat + 1 < 2^64) && (e != 0)) &&
    (p - (p/d)*d != 0) && (!(decide (q ≤ e)) || (e == q))

def atDiv (s : Fast) (d : Word) : Fast :=
  { s with pc := 21, x12 := d, x13 := s.x11 / d,
           c := decide (s.x11 / d ≤ d), z := d == s.x11 / d }

theorem quiet_step {s t u w} (hp : s.pc < 41) (safe : s.arithmeticOK = true) (he : s.emit = none)
    (hn : s.next = t) (tail : Trace t w u) : Trace s w u := by
  subst t
  simpa [he] using Trace.step ⟨hp, safe⟩ tail

theorem divisor_step (s : Fast) (h : s.pc = 21) (ok : continues s.x11 s.x12 = true) :
    Trace s [] (atDiv s (s.x12 + 1)) := by
  rcases s with ⟨pc, r0,r1,r2,r3,r4,r8,r9,r10,p,d,q,c,z⟩
  change pc = 21 at h
  subst pc
  change ((((d != 0) && decide (d.toNat + 1 < 2^64) && (d + 1 != 0)) &&
     (p - (p/d)*d != 0)) && (!(decide (p / (d + 1) ≤ d + 1)) ||
    (d + 1 == p / (d + 1)))) = true at ok
  rcases Bool.and_eq_true_iff.mp ok with ⟨safe, hc⟩
  rcases Bool.and_eq_true_iff.mp safe with ⟨bounds, hr⟩
  rcases Bool.and_eq_true_iff.mp bounds with ⟨db, nz'⟩
  rcases Bool.and_eq_true_iff.mp db with ⟨nz, inc⟩
  have prod : decide ((p/d).toNat * d.toNat ≤ p.toNat) = true := by
    apply decide_eq_true
    rw [BitVec.toNat_udiv]
    exact Nat.div_mul_le_self _ _
  have hr' : (p - (p / d) * d == 0) = false := Bool.not_eq_true' _ |>.mp hr
  let e := d + 1
  let a : Fast := ⟨21, r0,r1,r2,r3,r4,r8,r9,r10,p,d,q,c,z⟩
  let b := {a with pc := 22, x13 := p / d}
  let b' := {a with pc := 23, x13 := p - (p / d)*d}
  let f := {b' with pc := 24}
  let g := {f with pc := 25, x12 := e}
  let j := {g with pc := 26, x13 := p / e}
  let k := {j with pc := 27, c := decide (p / e ≤ e), z := e == p / e}
  apply quiet_step (s := a) (t := b) (of_decide_eq_true (show decide (21 < 41) = true from rfl)) nz rfl rfl
  apply quiet_step (s := b) (t := b') (of_decide_eq_true (show decide (22 < 41) = true from rfl)) prod rfl rfl
  apply quiet_step (s := b') (t := f) (of_decide_eq_true (show decide (23 < 41) = true from rfl)) rfl rfl
    (by simp only [b', a, f, Fast.next, hr', Bool.false_eq_true, ite_false])
  apply quiet_step (s := f) (t := g) (of_decide_eq_true (show decide (24 < 41) = true from rfl)) inc rfl rfl
  apply quiet_step (s := g) (t := j) (of_decide_eq_true (show decide (25 < 41) = true from rfl)) nz' rfl rfl
  apply quiet_step (s := j) (t := k) (of_decide_eq_true (show decide (26 < 41) = true from rfl)) rfl rfl rfl
  apply quiet_step (s := k) (t := atDiv a e) (of_decide_eq_true (show decide (27 < 41) = true from rfl)) rfl rfl
  · simp only [k,j,g,f,b',a,Fast.next,atDiv,e,hc,ite_true]
  · exact .done _

/-- Check on successive divisors, with a single materialized register tuple at the end. -/
def backEdges (p d : Word) : Nat → Bool
  | 0 => true
  | n+1 => backEdges p d n && continues p (d + BitVec.ofNat 64 n)

def afterEdges (s : Fast) (n : Nat) : Fast :=
  if n = 0 then s else atDiv s (s.x12 + BitVec.ofNat 64 n)

theorem edges_sound (s : Fast) (hpc : s.pc = 21) (n : Nat)
    (ok : backEdges s.x11 s.x12 n = true) : Trace s [] (afterEdges s n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    obtain ⟨prev, last⟩ := Bool.and_eq_true_iff.mp ok
    have h := ih prev
    have hpc' : (afterEdges s n).pc = 21 := by simp [afterEdges, atDiv]; split <;> simp_all
    have hx : (afterEdges s n).x11 = s.x11 := by simp [afterEdges]; split <;> rfl
    have hd : (afterEdges s n).x12 = s.x12 + BitVec.ofNat 64 n := by
      cases n <;> simp [afterEdges, atDiv]
    have step := divisor_step (afterEdges s n) hpc' (by simpa only [hx,hd] using last)
    have endEq : atDiv (afterEdges s n) ((afterEdges s n).x12 + 1) = afterEdges s (n+1) := by
      rw [hd]
      cases n <;> simp [afterEdges, atDiv, BitVec.ofNat_add, BitVec.add_assoc]
    rw [endEq] at step
    exact h.append step

inductive Action where
  | instructions (n : Nat)
  | divisorEdges (n : Nat)
  deriving Repr

def piece (s : Fast) : Action → Option (Fast × List Store)
  | .instructions n => walk n s
  | .divisorEdges n =>
    if s.pc = 21 ∧ backEdges s.x11 s.x12 n = true then some (afterEdges s n, []) else none

theorem piece_sound {s a t l} (h : piece s a = some (t,l)) : Trace s l t := by
  cases a with
  | instructions => exact walk_sound h
  | divisorEdges n =>
    simp only [piece] at h
    split at h
    next good =>
      obtain ⟨rfl,rfl⟩ := Option.some.inj h
      exact edges_sound s good.1 n good.2
    next => contradiction

def replay : List Action → Fast → Option (Fast × List Store)
  | [], s => some (s, [])
  | a::as, s => do
    let (u, m) ← piece s a
    let (t, l) ← replay as u
    return (t, m ++ l)

theorem replay_sound {as s t l} (h : replay as s = some (t,l)) : Trace s l t := by
  induction as generalizing s t l with
  | nil => simp [replay] at h; obtain ⟨rfl,rfl⟩ := h; exact .done _
  | cons a as ih =>
    cases hp : piece s a with
    | none => simp [replay,hp] at h
    | some pair =>
      rcases pair with ⟨u,m⟩
      cases hr : replay as u with
      | none => simp [replay,hp,hr] at h
      | some pair =>
        rcases pair with ⟨v,w⟩
        simp [replay,hp,hr] at h
        obtain ⟨rfl,rfl⟩ := h
        exact (piece_sound hp).append (ih hr)

end BinaryLCM
