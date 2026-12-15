/- Two actual executable source statistics supply this whole-family ANT result.
The new U300 output and existing M0 output are consumed through their SAME
physical total reads; actual host association and successful-stdio model differ. -/
import SynergyVectorC300.ReadConsumer
import SynergyVectorC300.CompleteProgram
import SynergyVectorC300.ObservedOutput
import SynergyMomentCHi.FinalProgram
namespace SynergyVectorC300.FinalProgram
open ScopedC ScopedC.Machine ScopedNumerical ScopedIO SynergyHeightC
open SynergyAnalytic SynergyAnalytic.HeightPoint
open IEANTN WinnerOriginalScalars WinnerNewHeightSource WinnerDirectKernel
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000
noncomputable section

def Scenario (platform : WorldIO.Platform) (initial : Stream)
    (trace : Nat→Stream) (final : WorldIO.World) : Prop :=
  trace 0=initial ∧
  WorldSource.SourceCall SynergyC.Header.layout code platform CompleteIOModel.policy
    3 "__wrap_main" [] ⟨Initialization.initializeBoundGlobals.getD Machine.empty,initial⟩
    (WorldIO.signed32 0) ⟨FullMainPrefix.cache,final.stream⟩ ∧
  ReadConsumer.Read ObservedOutput.total ∧
  final.stream.accepted=(trace 768).accepted++ObservedOutput.bytes ∧
  final.stream.delivered=final.stream.accepted.length

theorem scenario (platform : WorldIO.Platform) (initial : Stream) :
    ∃trace final,Scenario platform initial trace final := by
  obtain ⟨trace,final,out,first,source,read,bytes,delivered⟩:=CompleteProgram.complete platform initial
  have same : out=ObservedOutput.total :=
    (CompleteProgram.read_identity read).trans ObservedOutput.total_exact
  subst out
  refine ⟨trace,final,first,source,read,?_,delivered⟩
  rw [ObservedOutput.bytes_exact]
  simpa only [List.append_assoc] using bytes

theorem rounded300 : finitePNTCoefficient (vectorMassEnvelope
    SynergyVector300.rawUpper SynergyMomentMath.PNT300.massUpper 300) 300 ≤
      8732871/1000000000 := by
  norm_num [finitePNTCoefficient,vectorMassEnvelope,SynergyVector300.rawUpper,
    SynergyVector300.Data.rawUpper,SynergyMomentMath.PNT300.massUpper,momentTail]

theorem source_pi_psi_and_future (platform : WorldIO.Platform) (initial : Stream)
    (h : PrimaryInputs (3681/10000) (3599/10000))
    (hCHJ : OriginalCHJSource) (hrvm : ZeroCount.v1.rvm_error_bound)
    (hsmall : ZeroCount.v1.rvm_error_small)
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (hRH : RiemannHypothesisUpTo WinnerOriginalScalars.height)
    (hQRH : ZetaZeroFreeHalfPlane (7/8)) :
    ∃vectorTrace vectorFinal massTrace massFinal,
      Scenario platform initial vectorTrace vectorFinal ∧
      SynergyMomentCHi.FinalProgram.Scenario .mass platform initial massTrace massFinal ∧
      (HasPowerLogBound Eπ (8732871/1000000000) 0 (7/8) (_root_.Real.exp 300) ∧
       HasPowerLogBound Eψ (8732871/1000000000) 0 (7/8) (_root_.Real.exp 300)) ∧
      (∀A : ℝ,300 ≤ A→
        HasPowerLogBound Eπ (finitePNTCoefficient (vectorMassEnvelope
          SynergyVector300.rawUpper SynergyMomentMath.PNT300.massUpper A) A)
          0 (7/8) (_root_.Real.exp A) ∧
        HasPowerLogBound Eψ (finitePNTCoefficient (vectorMassEnvelope
          SynergyVector300.rawUpper SynergyMomentMath.PNT300.massUpper A) A)
          0 (7/8) (_root_.Real.exp A)) := by
  obtain ⟨vectorTrace,vectorFinal,vectorScenario⟩:=scenario platform initial
  obtain ⟨massTrace,massFinal,massScenario⟩:=SynergyMomentCHi.FinalProgram.scenario .mass platform initial
  have vectorRead:=vectorScenario.2.2.1
  have massRead:=massScenario.2.2.1
  have future : ∀A : ℝ,300 ≤ A→
      HasPowerLogBound Eπ (finitePNTCoefficient (vectorMassEnvelope
        SynergyVector300.rawUpper SynergyMomentMath.PNT300.massUpper A) A)
        0 (7/8) (_root_.Real.exp A) ∧
      HasPowerLogBound Eψ (finitePNTCoefficient (vectorMassEnvelope
        SynergyVector300.rawUpper SynergyMomentMath.PNT300.massUpper A) A)
        0 (7/8) (_root_.Real.exp A) := by
    intro A anchor
    exact ReadConsumer.pi_psi_future vectorRead massRead anchor h hCHJ hrvm hsmall hlow hRH hQRH
  have at300:=future 300 (by norm_num)
  have rounded : HasPowerLogBound Eπ (8732871/1000000000) 0 (7/8) (_root_.Real.exp 300) ∧
      HasPowerLogBound Eψ (8732871/1000000000) 0 (7/8) (_root_.Real.exp 300) := by
    constructor
    · intro x hx
      have value:=at300.1 x hx
      have positiveX : 0 < x:=(_root_.Real.exp_pos 300).trans_le hx
      simp only [pow_zero,mul_one] at value ⊢
      exact value.trans (mul_le_mul_of_nonneg_right rounded300 (by positivity))
    · intro x hx
      have value:=at300.2 x hx
      have positiveX : 0 < x:=(_root_.Real.exp_pos 300).trans_le hx
      simp only [pow_zero,mul_one] at value ⊢
      exact value.trans (mul_le_mul_of_nonneg_right rounded300 (by positivity))
  exact ⟨vectorTrace,vectorFinal,massTrace,massFinal,vectorScenario,massScenario,rounded,future⟩

#print axioms scenario
#print axioms rounded300
#print axioms source_pi_psi_and_future
end
end SynergyVectorC300.FinalProgram
