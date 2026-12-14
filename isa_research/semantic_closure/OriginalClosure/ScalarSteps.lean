import OriginalClosure.ScalarFetch

namespace OriginalClosure.Scalar
open SemanticFP SemanticFP.Arm FreshFP Float64

def perform (raw : Option (BitVec 32)) (op : BinOp) (d n m : Nat) (choice : Bool)
    (z : Fin 32 → Fin 2 → UInt64) (fpsr : Nat) : Option (UInt64 × UInt64 × Nat) := do
  let w ← raw
  let (dst,left,right) ← operands op w d n m
  observed op choice dst left right z fpsr

theorem perform_checked {raw : Option (BitVec 32)} {op : BinOp} {d n m : Nat}
    (h : check raw op d n m=true) (choice : Bool) (lo hi : Nat → UInt64) (fpsr : Nat) :
    perform raw op d n m choice (fun i j => if j=0 then lo i else hi i) fpsr =
      (sourceBinary (translate op) (lo n) (lo m)).map
        (fun (v,ix) => (v,0,RegisterSource.inexactFPSR fpsr ix)) := by
  obtain ⟨w,bytes,_,fields,_,left,right⟩ := checked h
  simp [perform,bytes,fields,observed_eq,left,right]

def fftStep (l : FFTCore.Layout) (code : Array (Option FFTCore.Instr)) (choice : Bool)
    (s : FFTCore.S) : Option FFTCore.S := do
  match FFT.current l code s with
  | some (.bin op d n m false) =>
    if s.pc.toNat % 4 != 0 then none else
    let raw := wordAt l.im ((s.pc-l.im.textBase).toNat/4)
    let (low,high,status) ← perform raw op d n m choice
      (fun i j => if j=0 then s.lo[i.val]! else s.hi[i.val]!) s.fpsr
    return {FFTCore.vw {s with pc := s.pc+4} d low high with fpsr := status}
  | _ => FFT.step l code s

private theorem found {α : Type} {arr : Array (Option α)} {i : Nat} {v : α}
    (h : arr[i]?.join=some v) : arr[i]?=some (some v) := by
  cases a : arr[i]? with
  | none => simp [a] at h
  | some val => simpa [a] using h

theorem fft_step_eq (l : FFTCore.Layout) (code : Array (Option FFTCore.Instr))
    (all : bound (fftRow l.im) code=true) (choice : Bool) :
    fftStep l code choice=FFT.step l code := by
  funext s
  cases atPC : FFT.current l code s with
  | none => simp [fftStep,atPC]
  | some ins =>
    cases ins <;> try (solve | simp [fftStep,atPC])
    case bin op d n m both =>
      cases both with
      | true => simp [fftStep,atPC]
      | false =>
        have good : check (wordAt l.im ((s.pc-l.im.textBase).toNat/4)) op d n m=true :=
          bound_at (row := fftRow l.im) (code := code) (i := (s.pc-l.im.textBase).toNat/4) (v := some (.bin op d n m false)) all (found atPC)
        have port := perform_checked good choice (fun i => s.lo[i]!) (fun i => s.hi[i]!) s.fpsr
        by_cases al : s.pc.toNat%4=0
        · cases h : sourceBinary (translate op) s.lo[n]! s.lo[m]! with
          | none => simp [fftStep,FFT.step,atPC,al,port,h]
          | some v =>
            obtain ⟨v,ix⟩ := v
            simp [fftStep,FFT.step,atPC,al,port,h,RegisterSource.inexact_eq,Arm.updateFPSR]
        · simp [fftStep,FFT.step,atPC,al]

def nuStep (im : Image) (code : Array (Option Strict.Op)) (choice : Bool)
    (s : Strict.State) : Option Strict.State := do
  match Nu.current im code s with
  | some (.bin op d n m) =>
    if s.pc.toNat % 4 != 0 then none else
    let raw := wordAt im ((s.pc-im.textBase).toNat/4)
    let (low,_,status) ← perform raw op d n m choice
      (fun i j => if j=0 then s.v[i.val]! else 0) s.fpsr
    return {s with pc := s.pc+4,v := s.v.set! d low,fpsr := status}
  | _ => Nu.step im code s

theorem nu_step_eq (im : Image) (code : Array (Option Strict.Op))
    (all : bound (nuRow im) code=true) (choice : Bool) : nuStep im code choice=Nu.step im code := by
  funext s
  cases atPC : Nu.current im code s with
  | none => simp [nuStep,atPC]
  | some ins =>
    cases ins <;> try (solve | simp [nuStep,atPC])
    case bin op d n m =>
      have good : check (wordAt im ((s.pc-im.textBase).toNat/4)) op d n m=true :=
        bound_at (row := nuRow im) (code := code) (i := (s.pc-im.textBase).toNat/4) (v := some (.bin op d n m)) all (found atPC)
      have port := perform_checked good choice (fun i => s.v[i]!) (fun _ => 0) s.fpsr
      by_cases al : s.pc.toNat%4=0
      · cases h : sourceBinary (translate op) s.v[n]! s.v[m]! <;> simp [nuStep,Nu.step,atPC,al,port,h]
      · simp [nuStep,Nu.step,atPC,al]

end OriginalClosure.Scalar
