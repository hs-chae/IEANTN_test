import SemanticFP.Stops
import FFTWPoly.ExactEndpoint

namespace SemanticFP.FFTError
open FreshFP FFTCore FFTWPoly ZeroFreeFFT

private theorem readList {α β : Type} (f : α → Option β) {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {i : ℕ} {x : α} (atX : xs[i]? = some x) : f x = ys[i]? := by
  induction xs generalizing ys i with
  | nil => simp at atX
  | cons a as ih =>
    cases e : f a with
    | none => simp [List.mapM_cons,e] at h
    | some b =>
      cases e2 : as.mapM f with
      | none => simp [List.mapM_cons,e,e2] at h
      | some bs =>
        simp [List.mapM_cons,e,e2] at h
        subst ys
        cases i <;> simp_all
        exact ih atX

private theorem expected (k : Fin 17) : fftwExpected.toList[k.val]? =
    some (ExactEndpoint.observedWord k).toUInt64 := by
  revert k; decide +kernel

private theorem decodes (k : Fin 17) :
    ∃ d : Arm.Value, Arm.unpack64 (ExactEndpoint.observedWord k).toUInt64 = some d ∧
      d.real = ExactEndpoint.observedValue k := by
  let w := (ExactEndpoint.observedWord k).toUInt64
  refine ⟨(Arm.unpack64 w).getD ⟨false,0⟩,?_⟩
  have h : ∀ k : Fin 17,
      let w := (ExactEndpoint.observedWord k).toUInt64
      let v := (Arm.unpack64 w).getD ⟨false,0⟩
      (Arm.unpack64 w).isSome ∧ v.real = ExactEndpoint.observedValue k := by decide +kernel
  have hh := h k
  refine ⟨?_,hh.2⟩
  change Arm.unpack64 w = some ((Arm.unpack64 w).getD _)
  cases eq : Arm.unpack64 w with
  | none => change (Arm.unpack64 w).isSome ∧ _ at hh; simp [eq] at hh
  | some v => rfl

/-- The argument is the value read from the actual terminal state. Failure to read
a word is observable and cannot satisfy the witness. -/
def Enclosed (read : ℕ → Option UInt64) : Prop :=
  ∀ k : Fin 17, ∃ w d, read k = some w ∧ Arm.unpack64 w = some d ∧
    |d.real - ExactEndpoint.exactCorrelation k| ≤ 1/1000000000

theorem enclosures (read : ℕ → Option UInt64)
    (h : (List.range 17).mapM read = some fftwExpected.toList) : Enclosed read := by
  intro k
  have val := (readList read h (List.getElem?_range k.isLt)).trans (expected k)
  obtain ⟨d,dec,eq⟩ := decodes k
  refine ⟨_,d,val,dec,?_⟩
  rw [eq,abs_le]
  obtain ⟨a,b⟩ := ExactEndpoint.all17_enclosed k
  unfold ExactEndpoint.lower at a
  unfold ExactEndpoint.upper at b
  constructor <;> linarith

/-- The floor and first-gap facts fixing the positivity of the true polynomial
consume the actual read values and their error enclosures. -/
theorem polynomial (read : ℕ → Option UInt64)
    (h : (List.range 17).mapM read = some fftwExpected.toList) (e : Enclosed read) :
    PolynomialCertificate 16 canonicalReal := by
  let v (i : ℕ) := ((Arm.unpack64 ((read i).getD 0)).getD ⟨false,0⟩).real
  let lo (i : ℕ) := v i - 1/1000000000
  let hi (i : ℕ) := v i + 1/1000000000
  have word (k : Fin 17) : v k = ExactEndpoint.observedValue k := by
    have r := (readList read h (List.getElem?_range k.isLt)).trans (expected k)
    obtain ⟨d,dec,eq⟩ := decodes k
    simpa [v,r,dec] using eq
  have bounds (k : Fin 17) : lo k ≤ ExactEndpoint.exactCorrelation k ∧
      ExactEndpoint.exactCorrelation k ≤ hi k := by
    obtain ⟨w,d,r,dec,b⟩ := e k
    have atV : v k = d.real := by simp [v,r,dec]
    simp only [lo,hi,atV]; rw [abs_le] at b; constructor <;> linarith
  have lpos (k : Fin 17) : 0 < lo k := by
    simpa only [lo,word,ExactEndpoint.lower] using ExactEndpoint.all17_positive_lower k
  have gap : hi 0 < 2*lo 1 := by
    have w0 := word ⟨0,by decide⟩
    have w1 := word ⟨1,by decide⟩
    simpa only [hi,lo,Fin.val_mk,w0,w1,ExactEndpoint.upper,ExactEndpoint.lower] using ExactEndpoint.first_gap
  apply polynomialCertificate_of_enclosures 16 (by decide) canonicalReal
    (fun k => (lo k : ℝ)) (fun k => (hi k : ℝ))
  · intro k hk
    rw [ExactEndpoint.exactCorrelation_cast]
    obtain ⟨l,u⟩ := bounds ⟨k,by omega⟩
    exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩
  · intro k hk; exact le_of_lt (by exact_mod_cast lpos ⟨k,by omega⟩)
  · exact_mod_cast gap
  · exact_mod_cast lpos ⟨0,by decide⟩

theorem processResult {s : S} (p : First (Process.step Scalar.ops) (Process.valid Scalar.ops)
    Process.atWrite 10814 ScalarProcess.initial s) :
    Enclosed (ScalarProcess.coeffAt s s.x[1]!) ∧ PolynomialCertificate 16 canonicalReal := by
  have h := (Process.writeArgumentsAtFirst p).2.2.2.2.2.2.2.1
  have e := enclosures _ h
  exact ⟨e,polynomial _ h e⟩

theorem vectorResult {s : S} (p : Path (FFT.step vectorLayout sourceTable)
    (FFT.valid vectorLayout sourceTable) 4959 concreteEntry s) :
    Enclosed (coeff s) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨t,q,_,_,w⟩ := FFT.vectorBody
  cases p.deterministic q
  have e := enclosures _ w
  exact ⟨e,polynomial _ w e⟩

theorem scalarPolynomial : PolynomialCertificate 16 canonicalReal :=
  let ⟨_,path⟩ := Process.firstWrite
  (processResult path).2

theorem vectorPolynomial : PolynomialCertificate 16 canonicalReal :=
  let ⟨_,path,_⟩ := FFT.vectorBody
  (vectorResult path).2

end SemanticFP.FFTError
