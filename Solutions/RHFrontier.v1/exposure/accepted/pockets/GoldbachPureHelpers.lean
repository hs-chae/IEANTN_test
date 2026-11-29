/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Vocabulary.CubePrimePockets

noncomputable section
namespace IEANTN.CubePrimePockets
open Real BigOperators

theorem mem_openPrimes {a b : ℝ} {p : ℕ} (hb : 0 ≤ b) :
    p ∈ openPrimes a b ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) < b := by
  simp only [openPrimes, Finset.mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hb]
  constructor
  · rintro ⟨⟨_,hP⟩,h1,h2⟩
    exact ⟨hP,h1,h2⟩
  · rintro ⟨hP,h1,h2⟩
    exact ⟨⟨h2.le,hP⟩,h1,h2⟩

theorem total_reps (L R : Finset ℕ) :
    ∑ s ∈ edgeSums L R, edgeReps L R s = L.card * R.card := by
  have h : Set.MapsTo pairSum (↑(L.product R) : Set (ℕ × ℕ)) (↑(edgeSums L R) : Set ℕ) := by
    intro x hx
    exact Finset.mem_image_of_mem _ hx
  have hh := Finset.card_eq_sum_card_fiberwise h
  calc
    _ = (L.product R).card := hh.symm
    _ = _ := Finset.card_product L R

theorem sumset_size {L R : Finset ℕ} (hL : L.Nonempty) (hR : R.Nonempty) :
    L.card + R.card ≤ (edgeSums L R).card + 1 := by
  classical
  let l := L.max' hL
  let r := R.min' hR
  have hl : l ∈ L := Finset.max'_mem L hL
  have hr : r ∈ R := Finset.min'_mem R hR
  let X := L.image (fun p => p+r)
  let Y := (R.erase r).image (fun q => l+q)
  have hX : X ⊆ edgeSums L R := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_image.mpr ⟨(p,r),Finset.mem_product.mpr ⟨hp,hr⟩,rfl⟩
  have hY : Y ⊆ edgeSums L R := by
    intro s hs
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_image.mpr ⟨(l,q),Finset.mem_product.mpr ⟨hl,(Finset.mem_erase.mp hq).2⟩,rfl⟩
  have hd : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro s hx hy
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,he'⟩ := Finset.mem_image.mp hy
    obtain ⟨hn,hq'⟩ := Finset.mem_erase.mp hq
    have h1 : p ≤ l := Finset.le_max' _ _ hp
    have h2 : r ≤ q := Finset.min'_le _ _ hq'
    omega
  have xcard : X.card = L.card := Finset.card_image_of_injOn (fun _ _ _ _ he => by omega)
  have ycard : Y.card = R.card-1 := by
    dsimp [Y]
    rw [Finset.card_image_of_injOn (fun _ _ _ _ he => by omega),Finset.card_erase_of_mem hr]
  have hh := Finset.card_le_card (Finset.union_subset hX hY)
  rw [Finset.card_union_of_disjoint hd,xcard,ycard] at hh
  omega

/-- Upper bound on the number of even integers in a finite subset of a
strictly open real interval. No assumption that the endpoints are integers. -/
theorem even_span {S : Finset ℕ} (hne : S.Nonempty) {A B : ℝ}
    (hS : ∀ s ∈ S, Even s ∧ A < (s:ℝ) ∧ (s:ℝ) < B) :
    (S.card:ℝ) < 1+(B-A)/2 := by
  have he {s : ℕ} (hs : s ∈ S) : 2*(s/2) = s := by
    simpa [(Nat.even_iff.mp (hS s hs).1)] using Nat.mod_add_div s 2
  let T := S.image (fun s => s/2)
  have hT : T.Nonempty := hne.image _
  have hCard : T.card = S.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb heq
    change a/2 = b/2 at heq
    have e1 := he ha
    have e2 := he hb
    omega
  have hSpan : ∀ t ∈ T, A < 2*(t:ℝ) ∧ 2*(t:ℝ)<B := by
    intro t ht
    obtain ⟨s,hs,hst⟩ := Finset.mem_image.mp ht
    change s/2 = t at hst
    have hh : 2*(t:ℝ) = (s:ℝ) := by exact_mod_cast (hst ▸ he hs)
    rw [hh]
    exact (hS _ hs).2
  let m := T.min' hT
  let M := T.max' hT
  have hmin : m ∈ T := Finset.min'_mem T hT
  have hmax : M ∈ T := Finset.max'_mem T hT
  have hs : T ⊆ Finset.Icc m M := by
    intro t ht
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ ht,Finset.le_max' _ _ ht⟩
  have hh := Finset.card_le_card hs
  rw [Nat.card_Icc,hCard] at hh
  have hmM : m ≤ M+1 := by
    have h := Finset.min'_le _ _ hmax
    change m ≤ M at h
    omega
  have hC : (S.card:ℝ) ≤ (M:ℝ)+1-m := by
    have hh' := (show (S.card:ℝ) ≤ ((M+1-m:ℕ):ℝ) by exact_mod_cast hh)
    simpa [Nat.cast_sub hmM] using hh'
  linarith [(hSpan m hmin).1,(hSpan M hmax).2]


end IEANTN.CubePrimePockets
