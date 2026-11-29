/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CubeMeshPacking
import Mathlib.NumberTheory.LucasPrimality

namespace CubeWindow.Cert

-- External generation is untrusted; the kernel checks these certificate data.
inductive DB where
  | nil
  | branch (p a : ℕ) (factors : List ℕ) (lo hi : DB)

def DB.find : DB → ℕ → Option (ℕ × List ℕ)
  | .nil, _ => none
  | .branch p a qs lo hi, n =>
    if n < p then lo.find n else if p < n then hi.find n else some (a,qs)

def mpow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | f+1, e =>
    if e = 0 then 1 % p else
      let b := mpow p a f (e/2)
      let c := (b*b)%p
      if e%2 = 0 then c else (c*a)%p

theorem mpow_cast (p a f e : ℕ) (he : e < 2^f) :
    (mpow p a f e : ZMod p) = (a : ZMod p)^e := by
  induction f generalizing e with
  | zero =>
    have h : e = 0 := by simp at he; omega
    subst e
    simp [mpow, ZMod.natCast_mod]
  | succ f ih =>
    by_cases h : e = 0
    · simp [mpow,h,ZMod.natCast_mod]
    have hf : e/2 < 2^f := by rw [pow_succ] at he; omega
    have hpow := ih (e/2) hf
    by_cases hm : e%2 = 0
    · have heq : e = e/2 + e/2 := by omega
      simp only [mpow, h, hm, ite_false, ite_true, ZMod.natCast_mod, Nat.cast_mul, hpow]
      rw [← pow_add]
      congr 1
      omega
    · have heq : e = e/2 + e/2 + 1 := by omega
      simp only [mpow, h, hm, ite_false, ite_true, ZMod.natCast_mod, Nat.cast_mul, hpow]
      rw [← pow_add, ← pow_succ]
      congr 1
      omega

theorem mpow_lt {p : ℕ} (hp : 0 < p) (a f e : ℕ) : mpow p a f e < p := by
  cases f <;> simp only [mpow]
  · exact Nat.mod_lt _ hp
  · split
    · exact Nat.mod_lt _ hp
    · split <;> exact Nat.mod_lt _ hp

def check (d : DB) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, p =>
    if p = 2 then true else
    match d.find p with
    | none => false
    | some (a,qs) =>
      decide (2 < p) && decide (p < 2^36) &&
      decide (qs.prod = p-1) &&
      decide (mpow p a 36 (p-1) = 1) &&
      qs.all (fun q => check d fuel q && decide (mpow p a 36 ((p-1)/q) ≠ 1))

theorem factor_mem {q : ℕ} (hq : q.Prime) {qs : List ℕ} (hqs : ∀ p ∈ qs, Nat.Prime p)
    (hd : q ∣ qs.prod) : q ∈ qs := by
  induction qs with
  | nil => simpa [Nat.dvd_one.mp (show q ∣ 1 from hd), Nat.not_prime_one] using hq
  | cons p ps ih =>
    have hpp := hqs p (by simp)
    rcases hq.dvd_mul.1 (show q ∣ p * ps.prod from hd) with hd | hd
    · rcases hpp.eq_one_or_self_of_dvd q hd with h | h
      · exact (Nat.not_prime_one (h ▸ hq)).elim
      · simp [h]
    · exact List.mem_cons_of_mem _ (ih (fun p hp => hqs p (List.mem_cons_of_mem _ hp)) hd)

theorem check_sound (d : DB) {f p : ℕ} (h : check d f p = true) : p.Prime := by
  induction f generalizing p with
  | zero => simp [check] at h
  | succ f ih =>
    by_cases h2 : p = 2
    · simpa [h2] using Nat.prime_two
    cases hd : d.find p with
    | none => simp [check, h2, hd] at h
    | some pair =>
      obtain ⟨a,qs⟩ := pair
      simp only [check, h2, ite_false, hd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hp,hpmax⟩,hprod⟩,hgen⟩,hq⟩ := h
      have hh : p-1 < 2^36 := (Nat.sub_le _ _).trans_lt hpmax
      have hprime : ∀ q ∈ qs, Nat.Prime q := fun q hq' => ih (hq q hq').1
      apply lucas_primality p (a : ZMod p)
      · rw [← mpow_cast p a 36 (p-1) hh, hgen, Nat.cast_one]
      · intro q hqp hdiv heq
        have hm : q ∈ qs := factor_mem hqp hprime (by rwa [hprod])
        let e := (p-1)/q
        have hel : e < 2^36 := (Nat.div_le_self _ _).trans_lt hh
        change (a : ZMod p)^e = 1 at heq
        rw [← mpow_cast p a 36 e hel, ← Nat.cast_one] at heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (mpow_lt (by omega) a 36 e),
          Nat.mod_eq_of_lt (by omega : 1 < p)] at hv
        exact (hq q hm).2 hv

structure Row where
  p₀ : ℕ
  p₁ : ℕ
  p₂ : ℕ
  p₃ : ℕ

def in_band (q base step p : ℕ) : Bool :=
  decide ((base+step)^3 < q^3*p) && decide (q^3*p < (base+q)^3)

def rowCheck (db : DB) (q base step : ℕ) (r : Row) : Bool :=
  decide (r.p₀ < r.p₁ ∧ r.p₁ < r.p₂ ∧ r.p₂ < r.p₃) &&
  ([r.p₀,r.p₁,r.p₂,r.p₃] : List ℕ).all (fun p => check db 36 p && in_band q base step p)

def cells (db : DB) (q step : ℕ) : ℕ → List Row → Bool
  | _, [] => true
  | base, row :: rest => rowCheck db q base step row && cells db q step (base+step) rest

def Four (z : ℝ) : Prop := 4 ≤ (primes (z^3) ((z+1)^3)).card

theorem row_sound {db : DB} {q base step : ℕ} {r : Row} (hq : 0 < q)
    (h : rowCheck db q base step r = true) {z : ℝ}
    (hl : (base : ℝ)/q ≤ z) (hr : z ≤ (↑base+↑step)/q) : Four z := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hz : 0 ≤ z := (by positivity : (0:ℝ) ≤ (base:ℝ)/q).trans hl
  simp only [rowCheck, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, in_band] at h
  let P : Finset ℕ := {r.p₀,r.p₁,r.p₂,r.p₃}
  have hP : P ⊆ primes (z^3) ((z+1)^3) := by
    intro p hp
    have hpl : p ∈ [r.p₀,r.p₁,r.p₂,r.p₃] := by simpa [P] using hp
    obtain ⟨hpp,h1,h2⟩ := h.2 p hpl
    apply mem_primes.2
    refine ⟨check_sound db hpp, ?_, ?_⟩
    · have hn : (↑base+↑step : ℝ)^3 < (q:ℝ)^3*(p:ℝ) := by exact_mod_cast h1
      apply lt_of_le_of_lt (show z^3 ≤ ((↑base+↑step)/q)^3 by gcongr)
      rw [div_pow, div_lt_iff₀ (by positivity : 0 < (q:ℝ)^3), mul_comm]
      exact hn
    · have hn : (q:ℝ)^3*(p:ℝ) < (↑base+↑q : ℝ)^3 := by exact_mod_cast h2
      have he : (↑base+↑q : ℝ)/q = ↑base/q+1 := by field_simp
      apply lt_of_lt_of_le _ (show (((↑base+↑q:ℝ)/q)^3) ≤ (z+1)^3 by rw [he]; gcongr)
      rw [div_pow, lt_div_iff₀ (by positivity : 0 < (q:ℝ)^3), mul_comm]
      exact hn
  have hc : P.card = 4 := by
    obtain ⟨h01,h12,h23⟩ := h.1
    simp [P, h01.ne,h12.ne,h23.ne,(h01.trans h12).ne,(h12.trans h23).ne,(h01.trans (h12.trans h23)).ne]
  unfold Four
  rw [← hc]
  exact Finset.card_le_card hP

theorem cells_sound {db : DB} {q step : ℕ} (hq : 0 < q) {rs : List Row}
    (hne : rs ≠ []) {base : ℕ} (h : cells db q step base rs = true) :
    ∀ z : ℝ, (base : ℝ)/q ≤ z → z ≤ (↑base + ↑step * ↑rs.length)/q → Four z := by
  induction rs generalizing base with
  | nil => contradiction
  | cons row rest ih =>
    intro z hl hr
    have hparts : rowCheck db q base step row = true ∧ cells db q step (base+step) rest = true := by
      simpa only [cells, Bool.and_eq_true] using h
    by_cases hR : z ≤ (↑base+↑step)/q
    · exact row_sound hq hparts.1 hl hR
    · cases rest with
      | nil => simp at hr; exact (hR hr).elim
      | cons row' more =>
        apply ih (by simp) hparts.2 z
        · push_cast
          exact (lt_of_not_ge hR).le
        · convert hr using 1
          simp [Nat.cast_add]
          ring

end CubeWindow.Cert
#print axioms CubeWindow.Cert.cells_sound
