import GaussianActualFourier
import Lean

open Lean Elab Command
open RHOnePrime.GaussianFourier RHOnePrime.GaussianKernel
open MeasureTheory
open scoped FourierTransform

example : 𝓕 (fun x : ℝ => (physicalF x : ℂ)) = fun x : ℝ => (physicalG x : ℂ) :=
  fourier_actual_physical
example : Continuous physicalF := continuous_physicalF
example : Function.Even physicalF := physicalF_even
example : Integrable physicalF := integrable_physicalF
example : Integrable physicalG := integrable_physicalG

run_cmd do
  let env ← getEnv
  let roots := #[
    `RHOnePrime.GaussianFourier.integrable_monomial,
    `RHOnePrime.GaussianFourier.fourier_gaussian,
    `RHOnePrime.GaussianFourier.hasDerivAt_polyWave,
    `RHOnePrime.GaussianFourier.fourier_mul_coordinate,
    `RHOnePrime.GaussianFourier.integrable_source_moment,
    `RHOnePrime.GaussianFourier.fourier_sourceWave,
    `RHOnePrime.GaussianFourier.step_step,
    `RHOnePrime.GaussianFourier.transform_evenSource,
    `RHOnePrime.GaussianFourier.coeffPoly_evenTransformCoeffs,
    `RHOnePrime.GaussianFourier.actual_even_expansion,
    `RHOnePrime.GaussianFourier.actual_even_transform,
    `RHOnePrime.GaussianFourier.actual_source_transform,
    `RHOnePrime.GaussianFourier.fourier_actual_physical,
    `RHOnePrime.GaussianFourier.integrable_complex_physicalF,
    `RHOnePrime.GaussianFourier.integrable_complex_physicalG,
    `RHOnePrime.GaussianFourier.integrable_physicalF,
    `RHOnePrime.GaussianFourier.integrable_physicalG,
    `RHOnePrime.GaussianFourier.continuous_physicalF,
    `RHOnePrime.GaussianFourier.continuous_physicalG,
    `RHOnePrime.GaussianFourier.physicalF_even,
    `RHOnePrime.GaussianFourier.physicalG_even]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for root in roots do
    let some (.thmInfo _) := env.find? root | throwError "Missing actual theorem {root}"
    let axioms ← collectAxioms root
    unless axioms.all allowed.contains do throwError "Unapproved transitive axiom {root}: {axioms}"
    logInfo m!"GAUSSIAN_FOURIER_ROOT {root} {axioms}"
  let edges := #[
    (`RHOnePrime.GaussianFourier.fourier_actual_physical, `RHOnePrime.GaussianFourier.fourier_sourceWave),
    (`RHOnePrime.GaussianFourier.fourier_actual_physical, `RHOnePrime.GaussianFourier.actual_source_transform),
    (`RHOnePrime.GaussianFourier.actual_source_transform, `RHOnePrime.GaussianFourier.transform_evenSource),
    (`RHOnePrime.GaussianFourier.actual_source_transform, `RHOnePrime.GaussianFourier.actual_even_transform),
    (`RHOnePrime.GaussianFourier.actual_even_transform, `RHOnePrime.GaussianFourier.coeffPoly_evenTransformCoeffs),
    (`RHOnePrime.GaussianFourier.actual_even_transform, `RHOnePrime.GaussianFourier.evenTransformCoeffs),
    (`RHOnePrime.GaussianFourier.actual_even_transform, `RHOnePrime.GaussianKernel.wingSource),
    (`RHOnePrime.GaussianFourier.fourier_sourceWave, `RHOnePrime.GaussianFourier.fourier_mul_coordinate),
    (`RHOnePrime.GaussianFourier.fourier_sourceWave, `RHOnePrime.GaussianFourier.fourier_gaussian),
    (`RHOnePrime.GaussianFourier.fourier_mul_coordinate, `Real.deriv_fourier),
    (`RHOnePrime.GaussianFourier.fourier_mul_coordinate, `RHOnePrime.GaussianFourier.hasDerivAt_polyWave),
    (`RHOnePrime.GaussianFourier.fourier_gaussian, `fourier_gaussian_pi),
    (`RHOnePrime.GaussianFourier.transform_evenSource, `RHOnePrime.GaussianFourier.step_step_map),
    (`RHOnePrime.GaussianFourier.coeffPoly_evenTransformCoeffs, `RHOnePrime.GaussianFourier.coeffPoly_evenStepCoeffs),
    (`RHOnePrime.GaussianFourier.integrable_complex_physicalF, `RHOnePrime.GaussianFourier.integrable_sourceWave),
    (`RHOnePrime.GaussianFourier.physicalF_even, `RHOnePrime.GaussianKernel.normSource_even)]
  for (consumer, provider) in edges do
    let some (.thmInfo info) := env.find? consumer | throwError "Missing consumer {consumer}"
    unless info.value.getUsedConstants.contains provider do
      throwError "Missing actual proof-value edge {consumer}->{provider}"
    logInfo m!"GAUSSIAN_FOURIER_EDGE {consumer}->{provider}"
  logInfo m!"GAUSSIAN_FOURIER_AUDIT_PASS roots={roots.size} edges={edges.size}"
