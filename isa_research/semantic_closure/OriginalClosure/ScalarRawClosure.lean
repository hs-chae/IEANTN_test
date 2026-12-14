import OriginalClosure.ScalarRawApplications
import OriginalClosure.ScalarRawInventory

namespace OriginalClosure.Scalar.Raw
open FreshFP SemanticFP FFTCore FFTWPoly ZeroFreeFFT

theorem erased_tag : wordAt strictNu 9=some (0x1e602840#32) ∧
    decode (wordAt strictNu 9)=some (.add,0,2,0) ∧
    nuRow strictNu 9 none=true ∧ decode (wordAt strictNu 9)≠nuTag none := by decide +kernel

theorem nu_closure :
    ∃ t, EveryFirst nu Nu.nuValid Nu.atReturn 12245 Strict.nuStart t ∧
      t.v[0]! = (0x3ea54461706c938b : UInt64) ∧ t.fpsr=16 := by
  rw [show nu=FPControl.Raw.step from funext (fun b => funext (nu_eq b))]
  obtain ⟨t,h,bits,status,_⟩ := FPControl.Raw.application
  exact ⟨t,h,bits,status⟩

theorem vector_closure : ∃ t, Vector.Every (fft vectorLayout sourceTable) (FFT.valid vectorLayout sourceTable)
    4959 concreteEntry t ∧ t.pc=0x210c1c ∧ t.fpsr=16 ∧ FFTError.Enclosed (coeff t) := by
  have eq : fft vectorLayout sourceTable=Vector.step vectorLayout sourceTable :=
    funext fun b => funext fun seed => (vector b seed).trans (Vector.vector_step b seed).symm
  rw [eq]
  exact Vector.workload_closure

private theorem schedule_first {g : S → Option S} {f : Bool → BitVec 128 → S → Option S}
    {valid stop : S → Prop} (eq : ∀ choice seed, f choice seed=g) {n s t} (path : First g valid stop n s t)
    (inputs : Nat → S → Bool × BitVec 128) (i : Nat) : Vector.schedule f inputs i n s=some t := by
  induction path generalizing i with
  | hit => rfl
  | next _ _ action _ ih => simp [Vector.schedule,eq,action,ih]

theorem scheduled_write (inputs : Nat → S → Bool × BitVec 128) (i : Nat) :
    ∃ t, Vector.schedule (fun choice seed => process seed choice) inputs i 10814 ScalarProcess.initial=some t ∧
      FFTError.Enclosed (ScalarProcess.coeffAt t t.x[1]!) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨t,path⟩ := Process.firstWrite
  exact ⟨t,schedule_first (fun choice seed => process_eq seed choice) path inputs i,FFTError.processResult path⟩

end OriginalClosure.Scalar.Raw
