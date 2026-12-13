import FFTWPoly.Canonical
import FFTWPoly.Binary64

/-! Exact mathematical endpoint and all17 bounds around the native observations.
This independent arithmetic check is not the missing FFTW source/caller proof. -/
namespace FFTWPoly.ExactEndpoint

open ZeroFreeFFT

def exactCorrelation (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (16 - k + 1), canonicalRat j * canonicalRat (j + k)

def observedWord : ℕ → ℕ
  | 0 => 4696253236285713922
  | 1 => 4695217523516775198
  | 2 => 4692763741880662107
  | 3 => 4687350551565217732
  | 4 => 4678261683143224548
  | 5 => 4511837340284485632
  | 6 => 4507101984221822976
  | 7 => 4662876864520118316
  | 8 => 4659264587174007238
  | 9 => 4525660487979943111
  | 10 => 4593947523484548330
  | 11 => 4649803800261013384
  | 12 => 4647053308415887014
  | 13 => 4593934505910123028
  | 14 => 4612935546874257652
  | 15 => 4637613154314515748
  | 16 => 4633598309133557760
  | _ => 0

def observedValue (k : ℕ) : ℚ := ZeroFreeFFT.Binary64.value (observedWord k)
def lower (k : ℕ) : ℚ := observedValue k - 1 / 1000000000
def upper (k : ℕ) : ℚ := observedValue k + 1 / 1000000000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem all17_enclosed : ∀ k : Fin 17,
    lower k ≤ exactCorrelation k ∧ exactCorrelation k ≤ upper k := by decide +kernel

theorem all17_positive_lower : ∀ k : Fin 17, 0 < lower k := by decide +kernel

theorem first_gap : upper 0 < 2 * lower 1 := by decide +kernel

theorem exactCorrelation_cast (k : ℕ) :
    autocorrelation 16 canonicalReal k = (exactCorrelation k : ℝ) := by
  simp [autocorrelation, exactCorrelation, canonicalReal]

/-- This is the full mathematical property, independently checked.
The program-verification acceptance theorem must still consume actual FFTW
source execution rather than substitute this direct arithmetic result. -/
theorem mathematical_endpoint : PolynomialCertificate 16 canonicalReal := by
  apply polynomialCertificate_of_enclosures 16 (by norm_num) canonicalReal
    (fun k => (lower k : ℝ)) (fun k => (upper k : ℝ))
  · intro k hk
    rw [exactCorrelation_cast]
    have h := all17_enclosed ⟨k, by omega⟩
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · intro k hk
    exact le_of_lt (by exact_mod_cast all17_positive_lower ⟨k, by omega⟩)
  · exact_mod_cast first_gap
  · exact_mod_cast all17_positive_lower ⟨0, by omega⟩

end FFTWPoly.ExactEndpoint
