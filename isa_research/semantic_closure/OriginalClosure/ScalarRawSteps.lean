import OriginalClosure.ScalarRawWords
import OriginalClosure.VectorApplications
import OriginalClosure.FPRawDispatch

namespace OriginalClosure.Scalar.Raw
open FreshFP SemanticFP

private def actFFT (raw : Option (BitVec 32)) (x : Operands) (choice : Bool) (s : FFTCore.S) : Option FFTCore.S := do
  if s.pc.toNat%4!=0 then none else
  let (op,d,n,m) := x
  let (lo,hi,status) ← perform raw op d n m choice (fun i j => if j=0 then s.lo[i.val]! else s.hi[i.val]!) s.fpsr
  return {FFTCore.vw {s with pc := s.pc+4} d lo hi with fpsr := status}

def fft (l : FFTCore.Layout) (code : Array (Option FFTCore.Instr)) (choice : Bool) (seed : BitVec 128)
    (s : FFTCore.S) : Option FFTCore.S :=
  let raw := wordAt l.im ((s.pc-l.im.textBase).toNat/4)
  match decode raw with
  | some args => actFFT raw args choice s
  | none => Vector.step l code choice seed s

theorem fft_eq {l : FFTCore.Layout} {code : Array (Option FFTCore.Instr)} (ok : audited fftTag l.im code=true)
    (size : l.im.text.size≤4*code.size) (old : bound (fftRow l.im) code=true)
    (vectors : bound (Vector.row l.im) code=true) (choice : Bool) (seed : BitVec 128) :
    fft l code choice seed=FFT.step l code := by
  funext s
  have word := at_pc ok size rfl ((s.pc-l.im.textBase).toNat/4)
  change _=fftTag (FFT.current l code s) at word
  rw [←fft_step_eq l code old choice]
  cases pc : FFT.current l code s with
  | none => simp [fft,fftStep,word,pc,fftTag,Vector.step_eq vectors old size]
  | some ins =>
    cases ins <;> try (solve | simp [fft,fftStep,word,pc,fftTag,Vector.step_eq vectors old size])
    case bin op d n m both =>
      cases both <;> simp [fft,fftStep,word,pc,fftTag,actFFT,Vector.step_eq vectors old size]

private def actNu (raw : Option (BitVec 32)) (x : Operands) (choice : Bool) (s : Strict.State) : Option Strict.State := do
  if s.pc.toNat%4!=0 then none else
  let (op,d,n,m) := x
  let (low,_,status) ← perform raw op d n m choice (fun i j => if j=0 then s.v[i.val]! else 0) s.fpsr
  return {s with pc := s.pc+4,v := s.v.set! d low,fpsr := status}

private def dispatchNu (raw : Option (BitVec 32)) (choice : Bool) (s : Strict.State) : Option Strict.State :=
  match decode raw with
  | some args => actNu raw args choice s
  | none => FPControl.Raw.step choice s

def nu (choice : Bool) (s : Strict.State) := dispatchNu (wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)) choice s

set_option maxRecDepth 131072 in
theorem nu_eq (choice : Bool) (s : Strict.State) : nu choice s=FPControl.Raw.step choice s := by
  have word := at_pc nu_table nu_size rfl ((s.pc-strictNu.textBase).toNat/4)
  change _=nuTag (Nu.current strictNu FPControl.strictCode s) at word
  unfold nu dispatchNu
  rw [word]
  cases pc : Nu.current strictNu FPControl.strictCode s with
  | none => rfl
  | some ins =>
    cases ins <;> try rfl
    case bin op d n m =>
      change actNu _ _ choice s=FPControl.Raw.step choice s
      rw [FPControl.Raw.same]
      simp [actNu,FPControl.nuStep,Scalar.nuStep,pc]

end OriginalClosure.Scalar.Raw
