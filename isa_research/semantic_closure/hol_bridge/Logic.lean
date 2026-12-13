import Terms
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace HOLBridge
namespace Logic

private def truth := (fun p : Prop => p) = (fun p => p)
private def conj (p q : Prop) :=
  (fun f : Prop → Prop → Prop => f p q) = (fun f => f truth truth)
private def impl (p q : Prop) := conj p q = p
private def allP (p : α → Prop) := p = (fun _ => truth)
private def exP (p : α → Prop) := allP (fun q => impl (allP (fun x => impl (p x) q)) q)

private theorem conj_spec (p q : Prop) : conj p q ↔ p ∧ q := by
  constructor
  · intro h
    have hp := congrFun h (fun a _ => a)
    have hq := congrFun h (fun _ b => b)
    exact ⟨hp.mpr rfl, hq.mpr rfl⟩
  · rintro ⟨hp, hq⟩
    have ep : p = truth := propext ⟨fun _ => rfl, fun _ => hp⟩
    have eq : q = truth := propext ⟨fun _ => rfl, fun _ => hq⟩
    rw [ep, eq]
    rfl

private theorem impl_spec (p q : Prop) : impl p q ↔ (p → q) := by
  constructor
  · intro h hp
    exact ((conj_spec p q).mp (h.mpr hp)).2
  · intro h
    exact propext ⟨fun pq => ((conj_spec p q).mp pq).1,
      fun hp => (conj_spec p q).mpr ⟨hp, h hp⟩⟩

private theorem all_spec (p : α → Prop) : allP p ↔ ∀ x, p x := by
  constructor
  · intro h x
    exact (congrFun h x).mpr rfl
  · intro h
    exact funext fun x => propext ⟨fun _ => rfl, fun _ => h x⟩

private theorem ex_spec (p : α → Prop) : exP p ↔ ∃ x, p x := by
  simp only [exP, all_spec, impl_spec]
  constructor
  · exact fun h => h (∃ x, p x) (fun x hx => ⟨x, hx⟩)
  · rintro ⟨x, hx⟩ q h
    exact h x hx

/-- The imported original operator denotes ordinary relational composition. -/
theorem seq_iff (φ : String → Type)
    (r : φ "B" → φ "C" → Prop) (s : φ "C" → φ "A" → Prop)
    (x : φ "B") (z : φ "A") :
    seq.eval (Env.nil (φ := φ)) r s x z ↔ ∃ y, r x y ∧ s y z := by
  change exP (fun y => conj (r x y) (s y z)) ↔ _
  simp only [ex_spec, conj_spec]

/-- The imported original refinement order denotes inclusion of all outcomes. -/
theorem subsumed_iff (φ : String → Type) (r s : φ "A" → φ "B" → Prop) :
    subsumed.eval (Env.nil (φ := φ)) r s ↔ ∀ x y, r x y → s x y := by
  change allP (fun x => allP (fun y => impl (r x y) (s x y))) ↔ _
  simp only [all_spec, impl_spec]

private def falseP := allP (fun p : Prop => p)
private theorem false_spec : ¬falseP := fun h => (all_spec _).mp h False

/-- At *every* input address the single updated cell has exactly the stated value.
The frame includes all other addresses with no finite support premise. -/
theorem cell_iff (φ : String → Type) (a : φ "A") (v : φ "B") (m n : φ "A" → φ "B") :
    cell.eval (Env.nil (φ := φ)) a v m n ↔
      n a = v ∧ ∀ q, q ≠ a → n q = m q := by
  change conj (n a = v) (allP (fun q => impl (impl (q = a) falseP) (n q = m q))) ↔ _
  simp only [conj_spec, all_spec, impl_spec, false_spec, imp_false]

theorem bus_iff (φ : String → Type) (a : φ "I" → φ "A") (v : φ "I" → φ "B")
    (m n : φ "A" → φ "B") :
    bus.eval (Env.nil (φ := φ)) a v m n ↔
      (∀ i, n (a i) = v i) ∧ ∀ q, (∀ i, q ≠ a i) → n q = m q := by
  change conj (allP (fun i => n (a i) = v i))
    (allP (fun q => impl (allP (fun i => impl (q = a i) falseP)) (n q = m q))) ↔ _
  simp only [conj_spec, all_spec, impl_spec, false_spec, imp_false]

#print axioms bus_iff
theorem frame_iff (φ : String → Type) (p q : φ "A") (f g : φ "B") :
    frame.eval (Env.nil (φ := φ)) p q f g ↔ p=q ∧ f=g := conj_spec _ _

theorem digit_iff (a b c p q r : Bool) :
    digit.eval (Env.nil (φ := fun _ => Nat)) False (a=true) (b=true) (c=true) (p=true) (q=true) (r=true) ↔
    r = (p ^^ q ^^ ((a && b) || ((a || b) && !c))) := by
  change ((r=true) = (((p=true) = (q=true)) =
    (((conj (a=true) (b=true)) = (conj (((a=true) = (b=true)) = False) ((c=true) = False))) = False))) ↔ _
  cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> cases r <;>
    simp [conj_spec,eq_iff_iff]

theorem ripple_iff (φ : String → Type) (x y s : φ "A" → Prop) (z : Prop)
    (first : φ "A") (next : φ "A" → φ "A") (hasNext : φ "A" → Prop) :
    ripple.eval (Env.nil (φ := φ)) x y s z first next hasNext ↔
    digit.eval (Env.nil (φ := φ)) z z z z (x first) (y first) (s first) ∧
    ∀ i, hasNext i → digit.eval (Env.nil (φ := φ)) z (x i) (y i) (s i) (x (next i)) (y (next i)) (s (next i)) := by
  let gate := digit.eval (Env.nil (φ := φ))
  change conj (gate z z z z (x first) (y first) (s first)) (allP (fun i =>
    impl (hasNext i) (gate z (x i) (y i) (s i) (x (next i)) (y (next i)) (s (next i))))) ↔ _
  refine (conj_spec _ _).trans (and_congr_right fun _ => ?_)
  refine (all_spec _).trans (forall_congr' fun i => ?_)
  exact impl_spec _ _

theorem finish_iff (φ : String → Type) (total : φ "A" → Prop) (p : φ "A") (f g : φ "B") :
    finish.eval (Env.nil (φ := φ)) total p f g ↔ ∃ q, total q ∧ frame.eval (Env.nil (φ := φ)) p q f g := by
  change exP (fun q => conj (total q) (frame.eval (Env.nil (φ := φ)) p q f g)) ↔ _
  exact (ex_spec _).trans (exists_congr fun q => conj_spec _ _)

theorem move_iff (φ : String → Type) (address pc : φ "A" → Prop)
    (access : φ "A" → φ "A" → φ "B" → Prop) (assemble : φ "A" → φ "A" → φ "A" → φ "B" → φ "C")
    (t : φ "C") (a p v : φ "A") (m : φ "B") :
    move.eval (Env.nil (φ := φ)) address pc access assemble t a p v m ↔
    address a ∧ pc p ∧ access a v m ∧ t = assemble a p v m := by
  change conj (address a) (conj (pc p) (conj (access a v m) (t=assemble a p v m))) ↔ _
  simp only [conj_spec]

#print axioms move_iff
#print axioms ripple_iff
#print axioms finish_iff
#print axioms digit_iff
#print axioms frame_iff
#print axioms cell_iff
#print axioms seq_iff
#print axioms subsumed_iff

end Logic
end HOLBridge
