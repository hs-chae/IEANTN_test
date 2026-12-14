import OriginalClosure.VectorFetch
import OriginalClosure.ScalarSteps

namespace OriginalClosure.Vector
open FreshFP SemanticFP

private theorem word_in_image {im : Image} {i : Nat} {w : BitVec 32} (hw : Scalar.wordAt im i=some w) :
    4*i < im.text.size := by
  cases first : im.text[4*i]? with
  | none => simp [Scalar.wordAt,first] at hw
  | some b => exact (Array.getElem?_eq_some_iff.mp first).1

theorem tags {im : Image} {code : Array (Option FFTCore.Instr)} (all : Scalar.bound (row im) code=true)
    (length : im.text.size≤4*code.size) (i : Nat) (f : Form) :
    (Scalar.wordAt im i).any (physical f)=tableTag f code[i]?.join := by
  cases entry : code[i]? with
  | some v =>
    have observed := (Bool.and_eq_true_iff.mp (Scalar.bound_at all entry)).1
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp observed
    cases f <;> simp only [Option.join_some] <;> first | exact beq_iff_eq.mp a | exact beq_iff_eq.mp b
  | none =>
    have outside := Array.getElem?_eq_none_iff.mp entry
    cases raw : Scalar.wordAt im i with
    | none => cases f <;> rfl
    | some w => have small := word_in_image raw; omega

def update (raw : Option (BitVec 32)) (f : Form) (choice : Bool) (seed : BitVec 128)
    (s : FFTCore.S) : Option FFTCore.S := do
  guard (s.pc.toNat%4=0)
  let (v,h,status) ← run raw f choice (fun i j => if j=0 then s.lo[i]! else s.hi[i]!) seed s.fpsr
  let w ← raw
  let (d,_,_,_) ← resolve f w
  return {FFTCore.vw {s with pc := s.pc+4} d v h with fpsr := status}

def step (l : FFTCore.Layout) (code : Array (Option FFTCore.Instr)) (choice : Bool) (seed : BitVec 128)
    (s : FFTCore.S) : Option FFTCore.S :=
  let raw := Scalar.wordAt l.im ((s.pc-l.im.textBase).toNat/4)
  if raw.any (physical .add) then update raw .add choice seed s
  else if raw.any (physical .mul) then update raw .mul choice seed s
  else Scalar.fftStep l code choice s

private theorem index {α} {arr : Array (Option α)} {i : Nat} {v : α} (h : arr[i]?.join=some v) :
    arr[i]?=some (some v) := by
  cases q : arr[i]? with
  | none => simp [q] at h
  | some val => simpa [q] using h

private theorem result {raw f d n m} (good : fieldsMatch raw f d n m=true)
    (choice : Bool) (seed : BitVec 128) (s : FFTCore.S) :
    update raw f choice seed s =
      (do guard (s.pc.toNat%4=0)
          let (lo,ix) ← Arm.sourceBinary (operator f) s.lo[n]! s.lo[m]!
          let (hi,iy) ← Arm.sourceBinary (operator f) s.hi[n]! s.hi[m]!
          return {FFTCore.vw {s with pc := s.pc+4} d lo hi with
            fpsr := RegisterSource.inexactFPSR (RegisterSource.inexactFPSR s.fpsr ix) iy}) := by
  have numeric := matched good choice (fun i (j : Fin 2) => if j=0 then s.lo[i]! else s.hi[i]!) seed s.fpsr
  simp only [fieldsMatch,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
  obtain ⟨⟨⟨bytes,hd⟩,_⟩,_⟩ := good
  have dest : (BitVec.ofNat 5 d).toNat=d := Nat.mod_eq_of_lt hd
  subst raw
  simp only [ite_true] at numeric
  by_cases aligned : s.pc.toNat%4=0
  · cases lower : Arm.sourceBinary (operator f) s.lo[n]! s.lo[m]! <;>
      cases upper : Arm.sourceBinary (operator f) s.hi[n]! s.hi[m]! <;>
      simp_all [update,resolves,Nat.mod_eq_of_lt hd]
  · simp [update,aligned]

theorem step_eq {l : FFTCore.Layout} {code : Array (Option FFTCore.Instr)}
    (all : Scalar.bound (row l.im) code=true) (scalar : Scalar.bound (Scalar.fftRow l.im) code=true)
    (length : l.im.text.size≤4*code.size) (choice : Bool) (seed : BitVec 128) :
    step l code choice seed=FFT.step l code := by
  funext s
  let i := (s.pc-l.im.textBase).toNat/4
  have add := tags all length i .add
  have mul := tags all length i .mul
  change _=tableTag .add (FFT.current l code s) at add
  change _=tableTag .mul (FFT.current l code s) at mul
  cases atPC : FFT.current l code s with
  | none => simp [step,i,add,mul,atPC,tableTag,Scalar.fft_step_eq _ _ scalar] at *
  | some ins =>
    have checked := Scalar.bound_at all (index atPC)
    cases ins <;> try (solve | simp [step,i,add,mul,atPC,tableTag,Scalar.fft_step_eq _ _ scalar] at *)
    case bin op d n m both =>
      cases both
      · simp [step,i,add,mul,atPC,tableTag,Scalar.fft_step_eq _ _ scalar] at *
      · have source := (Bool.and_eq_true_iff.mp checked).2
        cases op <;> simp [fromOp] at source
        all_goals
          have out := result source choice seed s
          simp only [atPC,tableTag,fromOp,beq_self_eq_true] at add mul
          unfold step
          by_cases aligned : s.pc.toNat%4=0 <;>
            simp_all [i,FFT.step,operator,translate,guard]

end OriginalClosure.Vector
