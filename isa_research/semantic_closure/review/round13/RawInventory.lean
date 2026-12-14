import CompleteDecode
namespace RoundThirteen
open FreshFP OriginalClosure OriginalClosure.FPControl
set_option maxRecDepth 131072
set_option maxHeartbeats 5000000

def assemble (a b c d : UInt8) :=
  BitVec.ofNat 32 (a.toNat ||| (b.toNat <<< 8) ||| (c.toNat <<< 16) ||| (d.toNat <<< 24))

def wordStream : List UInt8 → List (BitVec 32)
  | a::b::c::d::rest => assemble a b c d::wordStream rest
  | _ => []

private def listWord (xs : List UInt8) (i : Nat) : Option (BitVec 32) := do
  let a ← xs[4*i]?
  let b ← xs[4*i+1]?
  let c ← xs[4*i+2]?
  let d ← xs[4*i+3]?
  return assemble a b c d

private theorem stream_at (xs : List UInt8) (i : Nat) : (wordStream xs)[i]?=listWord xs i := by
  induction i generalizing xs with
  | zero =>
    rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> rfl
  | succ i ih =>
    rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;>
      simp [wordStream,listWord,Nat.mul_succ,Nat.add_assoc,List.getElem?_cons_succ] at *
    exact ih rest

theorem physical_word (im : Image) (i : Nat) : (wordStream im.text.toList)[i]? = Scalar.wordAt im i := by
  rw [stream_at]
  simp only [listWord,Scalar.wordAt,Array.getElem?_toList,assemble]

def hits (im : Image) (f : Form) := ((wordStream im.text.toList).zipIdx).filterMap
  fun pair => if rawTag f pair.1 then some pair.2 else none

theorem strict_raw_sites :
    hits strictNu .compareRegs=[26,32,36,62,68,72,76,89,111,119,133,141,155,163] ∧
    hits strictNu .compareZero=[] ∧ hits strictNu .select=[82] := by decide +kernel

theorem other_raw_sites (form : Form) :
    hits fftw form=[] ∧ hits scalarProgram form=[] ∧ hits fftProgram form=[] ∧ hits nu form=[] := by
  cases form <;> decide +kernel

theorem contains_iff_decodes (im : Image) (f : Form) (i : Nat) (w : BitVec 32)
    (h : Scalar.wordAt im i=some w) : i∈hits im f ↔ (decode f w).isSome=true := by
  have atWord := (physical_word im i).trans h
  rw [decode_iff_accepts]
  rw [show accepts f w=rawTag f w by simp [accepts,layout_eq,rawTag]]
  constructor
  · intro found
    obtain ⟨⟨v,j⟩,listed,kept⟩ := List.mem_filterMap.mp found
    simp only [List.mem_zipIdx_iff_getElem?] at listed
    by_cases keep : rawTag f v=true
    · have same : j=i := by simpa [keep] using kept
      subst j
      obtain rfl := Option.some.inj (listed.symm.trans atWord)
      exact keep
    · simp [keep] at kept
  · intro good
    apply List.mem_filterMap.mpr
    exact ⟨(w,i),by simpa only [List.mem_zipIdx_iff_getElem?] using atWord,by simp [good]⟩

theorem other_decoders_absent {im : Image} (which : im=fftw ∨ im=scalarProgram ∨ im=fftProgram ∨ im=nu)
    (f : Form) (i : Nat) (w : BitVec 32) (h : Scalar.wordAt im i=some w) : decode f w=none := by
  obtain ⟨a,b,c,d⟩ := other_raw_sites f
  have absent : hits im f=[] := by rcases which with rfl|rfl|rfl|rfl <;> assumption
  have impossible := contains_iff_decodes im f i w h
  cases eq : decode f w with
  | none => rfl
  | some v =>
    have bad := impossible.mpr (by simp [eq])
    simp [absent] at bad

#print axioms other_decoders_absent
#print axioms other_raw_sites
end RoundThirteen
