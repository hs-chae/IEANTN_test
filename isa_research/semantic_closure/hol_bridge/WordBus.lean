import DeepMind
import Preservation

namespace HOLBridge.DeepMind
open Arm64

def busTypes : String → Type
  | "A" => BitVec 64
  | "I" => BitVec 3
  | _ => BitVec 8

def laneAddress (a : BitVec 64) (i : BitVec 3) : BitVec 64 := a + i.zeroExtend 64
def laneValue (v : BitVec 64) (i : BitVec 3) : BitVec 8 := v.extractLsb' (8 * i.toNat) 8

def storeGraph (a v : BitVec 64) (m n : BitVec 64 → BitVec 8) : Prop :=
  bus.eval (Env.nil (φ := busTypes)) (laneAddress a) (laneValue v) m n

private theorem byte_write {V : Type} [VmMeta V] (m : Mem V) (a q : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 q = if q = a then v else m.read8 q := by
  by_cases h : q = a <;> simp [h, Mem.read8, Mem.write8]

private theorem lanes_exhaust (i : BitVec 3) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide +revert

private theorem store_lanes {V : Type} [VmMeta V] (m : Mem V) (a v : BitVec 64) (i : BitVec 3) :
    (m.write64 a v).read8 (laneAddress a i) = laneValue v i := by
  rcases lanes_exhaust i with h | h | h | h | h | h | h | h <;> subst i
  all_goals
    simp only [laneAddress, laneValue, Mem.write64, byte_write]
    simp (config := { decide := true }) only [BitVec.add_right_inj, ite_true, ite_false]
    all_goals rfl

private theorem store_frame {V : Type} [VmMeta V] (m : Mem V) (a v q : BitVec 64)
    (h : ∀ i, q ≠ laneAddress a i) : (m.write64 a v).read8 q = m.read8 q := by
  have off0 : q ≠ a + 0#64 := h 0#3
  have off1 : q ≠ a + 1#64 := h 1#3
  have off2 : q ≠ a + 2#64 := h 2#3
  have off3 : q ≠ a + 3#64 := h 3#3
  have off4 : q ≠ a + 4#64 := h 4#3
  have off5 : q ≠ a + 5#64 := h 5#3
  have off6 : q ≠ a + 6#64 := h 6#3
  have off7 : q ≠ a + 7#64 := h 7#3
  simp only [Mem.write64, byte_write, ite_eq_right off0, ite_eq_right off1, ite_eq_right off2, ite_eq_right off3, ite_eq_right off4, ite_eq_right off5, ite_eq_right off6, ite_eq_right off7]

theorem write64_graph {V : Type} [VmMeta V] (m : Mem V) (a v : BitVec 64)
    (n : BitVec 64 → BitVec 8) :
    storeGraph a v m.read8 n ↔ n = (m.write64 a v).read8 := by
  unfold storeGraph
  apply (Logic.bus_iff busTypes (laneAddress a) (laneValue v) m.read8 n).trans
  change ((∀ i, n (laneAddress a i) = laneValue v i) ∧
    ∀ q, (∀ i, q ≠ laneAddress a i) → n q = m.read8 q) ↔ _
  constructor
  · rintro ⟨inside, outside⟩
    funext q
    by_cases h : ∃ i, q = laneAddress a i
    · obtain ⟨i, rfl⟩ := h
      exact (inside i).trans (store_lanes m a v i).symm
    · have fr : ∀ i, q ≠ laneAddress a i := fun i hi => h ⟨i, hi⟩
      exact (outside q fr).trans (store_frame m a v q fr).symm
  · rintro rfl
    exact ⟨store_lanes m a v, store_frame m a v⟩

#print axioms write64_graph
end HOLBridge.DeepMind
