/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationFFTFullTransport
import PopulationFFTMath
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
noncomputable section
namespace RHFrontier.PopulationFFT
open RH080Next.FFTPV RH080Next.FFT
namespace Certificate

theorem input_same : Full.RH080Next.FFTPV.InputLoader.Profile.mathematicalInput .fap =
    PopulationForest17.input 131072 := by
  funext j
  rw [Full.RH080Next.FFTPV.InputLoader.mathematicalInput_formula]
  rfl

theorem seed_eq : IntegerModel.root 131072 = PopulationForest17.seed := by
  decide +kernel

def accepted : Full.RH080Next.FFTPV.MainCertificate.Certificate .fap :=
  Full.RH080Next.FFTPV.MainCertificate.Certificate.mk
  PopulationForest17.w17.tail PopulationForest17.stages PopulationForest17.output
  (by
    change IntegerModel.TwiddleTrace (IntegerModel.root 131072)
      (IntegerModel.unit,0) PopulationForest17.w17.tail
    rw [seed_eq]
    exact PopulationForest17.global_twiddle_trace
  ) (by
    change ((IntegerModel.unit,0)::PopulationForest17.w17.tail).length=65536
    rw [←RHFrontier.Population.FFTMath.top_table_shape]
    exact RHFrontier.Population.FFTMath.top_table_length
  ) (by
    intro t ht
    change IntegerModel.DecimationTrace (17-(t+1))
      ((IntegerModel.unit,0)::PopulationForest17.w17.tail) (PopulationForest17.stages (t+1))
    rw [←RHFrontier.Population.FFTMath.top_table_shape]
    exact RHFrontier.Population.FFTMath.all_stage_chains t ht
  ) (by
    rw [input_same]
    exact (RHFrontier.Population.FFTMath.input_mass_le 131072 (by norm_num)).trans (by norm_num)
  ) (by
    have h := IntegerModel.stage17_bounds PopulationForest17.seed PopulationForest17.w17.tail
      PopulationForest17.stages
      (by rw [←RHFrontier.Population.FFTMath.top_table_shape]
          exact RHFrontier.Population.FFTMath.top_table_length)
      RHFrontier.Population.FFTMath.seed_exact PopulationForest17.global_twiddle_trace
      (by intro t ht
          rw [←RHFrontier.Population.FFTMath.top_table_shape]
          exact RHFrontier.Population.FFTMath.all_stage_chains t ht)
    intro t ht j hj
    exact (h t ht j hj).trans (by norm_num)
  ) (by
    rw [input_same]
    exact PopulationForest17.complete_execution)

theorem accepted_sum : IntegerModel.absSum accepted.output =
    220368748782262221619679108522986623524380 := by
  have folded := IntegerModel.fold_absSum PopulationForest17.output 0
  simp only [Nat.zero_add] at folded
  exact folded.symm.trans PopulationForest17.total_checked

#print axioms input_same
#print axioms seed_eq
#print axioms accepted
#print axioms accepted_sum
end Certificate
end RHFrontier.PopulationFFT
