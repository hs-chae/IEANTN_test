/- The actual source total read supplies U300. Its enclosure is used as the
numerical premise of later ANT consumers, not an unused execution conjunct. -/
import SynergyVectorC300.FamilyAPI
import SynergyHeightC.MainTotalOutput
import SynergyMomentCHi.ReadConsumer
import SynergyAnalytic.SourceStatisticProfiles
import SynergyAnalytic.SourceAnchorTransfer
import SynergyVector300.Real
namespace SynergyVectorC300.ReadConsumer
open ScopedC ScopedC.Machine ScopedNumerical ScopedIO SynergyHeightC
open SynergyBasis SynergyAnalytic SynergyAnalytic.HeightPoint
open IEANTN WinnerOriginalScalars WinnerNewHeightSource WinnerDirectKernel
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 100000
noncomputable section

abbrev Read (out : ProofBox) : Prop :=
  evalExpr SynergyC.Header.layout FullMainPrefix.service 1
    (FullMainEdges.loopState (FamilyAPI.total 768) 768) (.var "total")=
    some (SynergyC.SourceIntervalMath.represented out,
      FullMainEdges.loopState (FamilyAPI.total 768) 768)

theorem read_identity {out : ProofBox} (read : Read out) : out=FamilyAPI.total 768 := by
  have same:=Option.some.inj (read.symm.trans
    (MainTotalOutput.read_total FullMainPrefix.service (FamilyAPI.total 768) 768))
  exact MainTotalOutput.represented_injective (congrArg Prod.fst same)

theorem vector_interval {out : ProofBox} (read : Read out) :
    RealBox.Contains 128 out (∑ i∈Finset.range 768,SynergyVector300.realTerm i) := by
  have same:=read_identity read
  exact Eq.mpr (congrArg (fun box : ProofBox=>
    RealBox.Contains 128 box (∑ i∈Finset.range 768,SynergyVector300.realTerm i)) same)
    SynergyVector300.vector_contains

theorem vector_upper {out : ProofBox} (read : Read out) :
    (∑ i∈Finset.range 768,SynergyVector300.realTerm i) ≤ SynergyVector300.rawUpper := by
  have same:=read_identity read
  have scalePos:=RealBox.scale_real_pos 128
  have upper:=(vector_interval read).2
  apply ((le_div_iff₀ scalePos).2 upper).trans
  apply (div_le_div_iff₀ scalePos (by norm_num : (0:ℝ) < 1000000000000)).2
  rw [same]
  exact_mod_cast SynergyVector300.Data.upper_word

theorem finite_from_reads {out massOut : ProofBox} (read : Read out)
    (massRead : SynergyMomentCHi.ReadConsumer.Read .mass massOut)
    {A : ℝ} (anchor : 300 ≤ A) :
    finiteCoefficient SynergyMomentMath.Real.mass SynergyMomentMath.Real.dValue 768 A ≤
      vectorMassEnvelope SynergyVector300.rawUpper SynergyMomentMath.PNT300.massUpper A := by
  have vector : unpairedCoefficient SynergyMomentMath.Real.mass
      SynergyMomentMath.Real.dValue 768 300 ≤ SynergyVector300.rawUpper:=vector_upper read
  exact finiteCoefficient_vector_mass_future SynergyMomentMath.Bounds.mass_nonnegative
    SynergyMomentMath.Bounds.d_range vector (SynergyMomentCHi.ReadConsumer.mass_upper massRead) anchor

theorem pi_psi_future {out massOut : ProofBox} (read : Read out)
    (massRead : SynergyMomentCHi.ReadConsumer.Read .mass massOut)
    {A : ℝ} (anchor : 300 ≤ A)
    (h : PrimaryInputs (3681/10000) (3599/10000))
    (hCHJ : OriginalCHJSource) (hrvm : ZeroCount.v1.rvm_error_bound)
    (hsmall : ZeroCount.v1.rvm_error_small)
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (hRH : RiemannHypothesisUpTo WinnerOriginalScalars.height)
    (hQRH : ZetaZeroFreeHalfPlane (7/8)) :
    HasPowerLogBound Eπ (finitePNTCoefficient (vectorMassEnvelope
      SynergyVector300.rawUpper SynergyMomentMath.PNT300.massUpper A) A)
      0 (7/8) (_root_.Real.exp A) ∧
    HasPowerLogBound Eψ (finitePNTCoefficient (vectorMassEnvelope
      SynergyVector300.rawUpper SynergyMomentMath.PNT300.massUpper A) A)
      0 (7/8) (_root_.Real.exp A) := by
  have finite:=finite_from_reads read massRead anchor
  have nonnegative : 0 ≤ vectorMassEnvelope SynergyVector300.rawUpper
      SynergyMomentMath.PNT300.massUpper A := by
    unfold vectorMassEnvelope
    have start : 0 ≤ A-300:=by linarith
    have denominator : 0 < A-77:=by linarith
    have vector : 0 ≤ SynergyVector300.rawUpper:=by
      norm_num [SynergyVector300.rawUpper,SynergyVector300.Data.rawUpper]
    have mass : 0 ≤ SynergyMomentMath.PNT300.massUpper:=by
      norm_num [SynergyMomentMath.PNT300.massUpper]
    positivity
  exact pi_psi_anchor_of_finite heightEndpoint_monotone heightEndpoint_zero heightEndpoint_last
    anchor nonnegative finite
    (SynergyMomentMath.PointCaps.actual_caps SourceMomentSumsV1.Real.domains h hRH)
    h hCHJ hrvm hsmall hlow hRH hQRH

#print axioms read_identity
#print axioms vector_interval
#print axioms vector_upper
#print axioms finite_from_reads
#print axioms pi_psi_future
end
end SynergyVectorC300.ReadConsumer
