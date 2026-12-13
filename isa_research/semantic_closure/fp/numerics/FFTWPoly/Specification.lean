import Mathlib

namespace ZeroFreeFFT

noncomputable def autocorrelation (d : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d - k + 1), c j * c (j + k)

end ZeroFreeFFT
