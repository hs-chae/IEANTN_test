import OriginalClosure.VectorApplications

namespace OriginalClosure.Vector
open FreshFP FFTCore SemanticFP

/-- Both optional machines agree on all states at a vector arithmetic instruction.
    A failed lower or upper operation in the finite model is preserved as well. -/
theorem two_lane_states (choice : Bool) (seed : BitVec 128) (s : S) (op : Float64.BinOp) (d n m : Nat)
    (atPC : FFT.current vectorLayout sourceTable s=some (.bin op d n m true)) :
    step vectorLayout sourceTable choice seed s=tickIn vectorLayout sourceTable s := by
  rw [vector_step]
  have index := atPC
  unfold FFT.current at index
  by_cases aligned : s.pc.toNat%4=0
  · simp [FFT.step,tickIn,atPC,index,aligned,operate_eq_reference,Arm.binary_source_agrees,
          RegisterSource.inexact_eq,←FFT.lane_flags]
  · simp [FFT.step,tickIn,aligned]

inductive Every (f : Bool → BitVec 128 → S → Option S) (valid : S → Prop) : Nat → S → S → Prop
  | done (s) : Every f valid 0 s s
  | next {s u t k} : valid s → (∀ choice seed, f choice seed s=some u) → Every f valid k u t → Every f valid (k+1) s t

private theorem every_of_path {f : Bool → BitVec 128 → S → Option S} {g : S → Option S} {valid : S → Prop}
    (eq : ∀ choice seed, f choice seed=g) {k s t} (p : Path g valid k s t) : Every f valid k s t := by
  induction p with
  | stop s => exact .done s
  | next ok action _ tail => exact .next ok (fun b v => eq b v ▸ action) tail

theorem workload_closure :
    ∃ t, Every (step vectorLayout sourceTable) (FFT.valid vectorLayout sourceTable) 4959 concreteEntry t ∧
      t.pc=0x210c1c ∧ t.fpsr=16 ∧ FFTError.Enclosed (coeff t) := by
  obtain ⟨t,path,pc,status,_⟩ := FFT.vectorBody
  exact ⟨t,every_of_path vector_step path,pc,status,(returned ((vector_step false 0).symm ▸ path)).1⟩

end OriginalClosure.Vector
