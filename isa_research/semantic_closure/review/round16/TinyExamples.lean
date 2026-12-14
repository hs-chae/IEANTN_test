import TinyStep
import Subnormal

namespace ExactTiny
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048
open FreshFP SemanticFP SemanticFP.Arm RoundFifteen

theorem first_unit : Domain pos neg ∧ sum pos neg=unit ∧ fraction pos neg=1 := by
  have nx : Normal pos := by decide +kernel
  have ny : Normal neg := by decide +kernel
  have u : units pos+units neg=1 := by decide +kernel
  have eq := sum_units pos neg nx ny
  rw [u] at eq
  have eq' : sum pos neg=unit := by simpa using eq
  have den : |sum pos neg|=unit := by rw [eq',abs_of_pos unit_pos]
  have upper : unit<pow2 (-1022) := zpow_lt_zpow_right₀ (by decide : (1:ℚ)<2) (by decide : (-1074:ℤ)< -1022)
  exact ⟨⟨nx,ny,by decide +kernel,den ▸ unit_pos,den ▸ upper⟩,eq',by unfold fraction; rw [u]; decide⟩

theorem scalar_real_word (fpsr : Nat) :
    scalarStep 0x1e602840 {scalar with fpsr:=fpsr} =
      some {scalar with pc:=0x400028,v:=scalar.v.set! 0 1,fpsr:=fpsr} := by
  have pc : OriginalClosure.Scalar.Raw.decode (some 0x1e602840)=some (.add,0,2,0) := by decide +kernel
  have h := scalar_new ({scalar with fpsr:=fpsr}) pc (by decide : scalar.pc.toNat%4=0) first_unit.1
  have sgn : decide (sum pos neg<0)=false := by simp [first_unit.2.1,unit_pos.not_gt]
  change scalarStep _ _ = some {scalar with
    pc := 0x400028
    v := scalar.v.set! 0 (bits (decide (sum pos neg<0)) (fraction pos neg))
    fpsr := fpsr} at h
  simpa only [sgn,first_unit.2.2,show bits false 1=1 from by decide +kernel] using h

theorem vector_real_word (fpsr : Nat) :
    vectorStep 0x4e62d480 {vector with fpsr:=fpsr} =
      some {FFTCore.vw {vector with pc:=0x210b38} 0 1 0x4000000000000000 with fpsr:=fpsr} := by
  have low := new_lane pos neg fpsr first_unit.1
  have sgn : decide (sum pos neg<0)=false := by simp [first_unit.2.1,unit_pos.not_gt]
  rw [sgn,first_unit.2.2] at low
  have old : sourceBinary .add one one=some (0x4000000000000000,false) := by
    rw [←binary_source_agrees]
    change binary64 (translate Float64.BinOp.add) one one=_
    rw [←operate_eq_reference]; decide +kernel
  have hi : lane one one fpsr=some (0x4000000000000000,fpsr) := preserve_success (by
    simp [oldLane,old,RegisterSource.inexact_eq,updateFPSR])
  exact vector_new {vector with fpsr:=fpsr} (OriginalClosure.Vector.resolves .add 0 4 2)
    (by decide : vector.pc.toNat%4=0) low hi

theorem old_cancellation {x y} (a : Normal x) (b : Normal y)
    (opp : UnpackSource.signField x≠UnpackSource.signField y) (zero : sum x y=0) (fpsr : Nat) :
    add 0 x y fpsr=none ∧ lane x y fpsr=some (0,fpsr) := by
  have no : ¬Domain x y := fun h => (abs_pos.mp h.2.2.2.1) zero
  have ha := normal_operand x a
  have hb := normal_operand y b
  have z : (value x).real + signed (value y).sign (value y).magnitude=0 := by
    change (value x).real+(value y).real=0
    rw [(UnpackSource.accepted_value ha).2,(UnpackSource.accepted_value hb).2]
    exact zero
  have signs : ((value x).sign && (value y).sign)=false := by
    change (UnpackSource.signField x && UnpackSource.signField y)=false
    cases sx : UnpackSource.signField x <;> cases sy : UnpackSource.signField y <;> simp_all
  have old : sourceBinary .add x y=some (0,false) := by
    rw [←binary_source_agrees,binary64,ha,hb]
    simp [calculate,z,round64,zeroBits]
    simpa using signs
  exact ⟨outside _ _ _ no,preserve_success (by simp [oldLane,old,RegisterSource.inexact_eq,updateFPSR])⟩

#print axioms scalar_real_word
#print axioms vector_real_word
#print axioms old_cancellation
end ExactTiny
