import Mathlib.Data.Finset.Card
import OriginalClosure.FloatingCoverage
import OriginalClosure.MaskCardinality

namespace OriginalClosure.FloatingAbsence
open MaskCardinality

private theorem overlap_bits (w a b : BitVec 32) :
    ((w &&& a ^^^ (w &&& b)) &&& (a &&& b))=(0#32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_zero]
  cases w.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> decide

theorem exclusive {c d : Cube} (apart : separated c d=true) {w : BitVec 32}
    (hc : domain c w) (hd : domain d w) : False := by
  unfold domain at hc hd
  simp [separated,←hc,←hd,overlap_bits] at apart

private instance : Fintype (BitVec 32) := Fintype.ofEquiv (Fin (2^32)) BitVec.equivFin.toEquiv.symm

private def wordSet (c : Cube) : Finset (BitVec 32) :=
  Finset.univ.filter (fun w => w &&& mask c=value c)

private theorem member {w : BitVec 32} {c : Cube} : w∈wordSet c ↔ domain c w := by
  simp [wordSet,domain]

private theorem word_card (c : Cube) : (wordSet c).card=count 32 (mask c) (value c) := by
  rw [←MaskCardinality.card]
  exact (Fintype.card_subtype (fun w : BitVec 32 => w &&& mask c=value c)).symm

def admittedWords : List Cube → Finset (BitVec 32)
  | [] => ∅
  | c::cs => wordSet c ∪ admittedWords cs

theorem in_union {w : BitVec 32} (cs : List Cube) :
    w∈admittedWords cs ↔ ∃ c∈cs, domain c w := by
  induction cs with
  | nil => simp [admittedWords]
  | cons c cs ih => simp [admittedWords,member,ih]

theorem union_card {cs : List Cube} (apart : cs.Pairwise (fun x y => separated x y=true)) :
    (admittedWords cs).card=(cs.map (fun c => count 32 (mask c) (value c))).sum := by
  induction cs with
  | nil => simp [admittedWords]
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
    have disj : Disjoint (wordSet c) (admittedWords cs) := by
      apply Finset.disjoint_left.mpr
      intro w hc rest
      obtain ⟨d,hd,hwd⟩ := (in_union cs).mp rest
      exact exclusive (head d hd) (member.mp hc) hwd
    simp only [admittedWords,Finset.card_union_of_disjoint disj,word_card,ih tail,List.map_cons,List.sum_cons]

theorem counts : cubes.map (fun c => count 32 (mask c) (value c))=
    [131072,131072,131072,131072,131072,65536,131072,65536,32768,8192] := by decide +kernel

/-- Cardinality in the space of distinct 32-bit physical words. The masks
    intentionally include reserved variants outside the narrower XML diagrams. -/
theorem raw_word_count : (admittedWords cubes).card=958464 := by
  rw [union_card disjoint_cubes,counts]
  decide +kernel

end OriginalClosure.FloatingAbsence
