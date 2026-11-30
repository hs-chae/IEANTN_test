/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FanBuchstabTransfer
import Mathlib
set_option autoImplicit false
namespace ButheRepair.FanPomerance.RealCounts
open Real Filter Set
open scoped Topology

noncomputable def Phi (x y : Real) : Nat := Buchstab.PhiLE ⌊x⌋₊ ⌊y⌋₊
noncomputable def PhiLeft (x : Real) (p : Nat) : Nat := Buchstab.PhiLT ⌊x⌋₊ p

def OpenBound (k : Nat) (c : Real) : Prop :=
  ∀ x y : Real, 241≤y → y^2≤x → x<y^k → (Phi x y : Real)≤c*x/log y

def ClosedBound (k : Nat) (c : Real) : Prop :=
  ∀ x y : Real, 241≤y → y^2≤x → x≤y^k → (Phi x y : Real)≤c*x/log y

theorem floor_stable_right {y : Real} (hy : 0≤y) :
    ∀ᶠ z in 𝓝[>] y, ⌊z⌋₊=⌊y⌋₊ := by
  have high : ∀ᶠ z : Real in 𝓝[>] y, z<(⌊y⌋₊ : Real)+1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (Nat.lt_floor_add_one y))
  filter_upwards [high,(self_mem_nhdsWithin : ∀ᶠ z : Real in 𝓝[>] y, y<z)] with z hz hyz
  exact (Nat.floor_eq_iff (hy.trans hyz.le)).2 ⟨(Nat.floor_le hy).trans hyz.le,hz⟩

theorem floor_stable_left_nat (p : Nat) (hp : 1≤p) :
    ∀ᶠ z : Real in 𝓝[<] (p : Real), ⌊z⌋₊=p-1 := by
  have pred : ((p-1 : Nat) : Real)+1=(p : Real) := by
    simp only [Nat.cast_sub hp,Nat.cast_one]
    ring
  have before : ((p-1 : Nat) : Real)<(p : Real) := by linarith only [pred]
  have low : ∀ᶠ z : Real in 𝓝[<] (p : Real), ((p-1 : Nat) : Real)<z :=
    nhdsWithin_le_nhds (eventually_gt_nhds before)
  filter_upwards [low,(self_mem_nhdsWithin : ∀ᶠ z : Real in 𝓝[<] (p : Real), z<(p : Real))]
    with z hz hz'
  apply (Nat.floor_eq_iff ((Nat.cast_nonneg (p-1)).trans hz.le)).2
  exact ⟨hz.le,by simpa only [pred,Set.mem_Iio] using hz'⟩

/-- At x=y^k vary the cutoff from the RIGHT, so its actual floor stays fixed. -/
theorem closed_of_open {k : Nat} {c : Real} (hk : 3≤k) (h : OpenBound k c) :
    ClosedBound k c := by
  intro x y hy hx hX
  by_cases openTop : x<y^k
  · exact h x y hy hx openTop
  have endpoint : x=y^k := le_antisymm hX (le_of_not_gt openTop)
  have positive : 1<y := by linarith only [hy]
  have strictSquare : y^2<x := by
    rw [endpoint]
    exact pow_lt_pow_right₀ positive (by omega)
  have squareNear : ∀ᶠ z : Real in 𝓝[>] y, z^2<x :=
    nhdsWithin_le_nhds ((continuousAt_id.pow 2).tendsto.eventually
      (eventually_lt_nhds strictSquare))
  have logNonzero : log y≠0 := ne_of_gt (log_pos positive)
  have quotient : ContinuousAt (fun z : Real => c*x/log z) y :=
    continuousAt_const.div (continuousAt_log (by linarith only [positive])) logNonzero
  apply ge_of_tendsto (x := 𝓝[>] y) (quotient.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [floor_stable_right (by linarith only [hy]),squareNear,
    (self_mem_nhdsWithin : ∀ᶠ z : Real in 𝓝[>] y, y<z)] with z floors square after
  change y<z at after
  have power : x<z^k := by
    rw [endpoint]
    exact pow_lt_pow_left₀ after (by linarith only [positive]) (by omega)
  have bound := h x z (by linarith only [hy,after]) square.le power
  simpa only [Phi,floors] using bound

/-- At a prime cutoff, approach from the LEFT to preserve the source convention. -/
theorem prime_left_of_closed {k : Nat} {c x : Real} (h : ClosedBound k c)
    {p : Nat} (hp : Nat.Prime p) (hplo : (241 : Real)<p)
    (h2 : (p : Real)^2≤x) (hk : x<(p : Real)^k) :
    (PhiLeft x p : Real)≤c*x/log p := by
  have pOne : 1≤p := hp.one_lt.le
  have pPositive : 1<(p : Real) := by linarith only [hplo]
  have lowNear : ∀ᶠ z : Real in 𝓝[<] (p : Real), 241≤z :=
    nhdsWithin_le_nhds (eventually_ge_nhds hplo)
  have powerNear : ∀ᶠ z : Real in 𝓝[<] (p : Real), x<z^k :=
    nhdsWithin_le_nhds ((continuousAt_id.pow k).tendsto.eventually
      (eventually_gt_nhds hk))
  have logNonzero : log (p : Real)≠0 := ne_of_gt (log_pos pPositive)
  have quotient : ContinuousAt (fun z : Real => c*x/log z) (p : Real) :=
    continuousAt_const.div (continuousAt_log (by linarith only [pPositive])) logNonzero
  apply ge_of_tendsto (x := 𝓝[<] (p : Real))
    (quotient.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [floor_stable_left_nat p pOne,lowNear,powerNear,
    (self_mem_nhdsWithin : ∀ᶠ z : Real in 𝓝[<] (p : Real), z<(p : Real))]
    with z floors lower power before
  have square : z^2≤x :=
    (pow_le_pow_left₀ (by linarith only [lower] : 0≤z) before.le 2).trans h2
  have bound := h x z lower square power.le
  simpa only [Phi,PhiLeft,floors,Buchstab.PhiLE,Buchstab.PhiLT,Nat.sub_add_cancel pOne]
    using bound

theorem real_buchstab {x y z : Real} (hx : 0≤x) (hy : 0≤y) (hyz : y≤z) :
    Phi x y = Phi x z +
      ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : Nat => y<(p : Real)), PhiLeft (x/(p : Real)) p := by
  classical
  have base := Buchstab.phi_buchstab (N := ⌊x⌋₊) (Nat.floor_mono hyz)
  have indices : (Nat.primesLE ⌊z⌋₊).filter (fun p => ⌊y⌋₊<p) =
      (Nat.primesLE ⌊z⌋₊).filter (fun p : Nat => y<(p : Real)) := by
    ext p
    simp only [Finset.mem_filter,Nat.floor_lt hy]
  rw [indices] at base
  simpa only [Phi,PhiLeft,Nat.floor_div_natCast] using base
#print axioms closed_of_open
#print axioms prime_left_of_closed
#print axioms real_buchstab
end ButheRepair.FanPomerance.RealCounts
