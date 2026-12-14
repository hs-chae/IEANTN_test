import RawReturn

namespace RawAdd
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource ExactTiny

theorem finite_form {x y} (a : Finite x) (b : Finite y) (fpsr : Nat) :
    source 0 x y fpsr =
      if (unpack x false).cls=.zero ∧ (unpack y false).cls=.zero ∧ (unpack x false).sign=(unpack y false).sign then
        some (zeroBits (unpack x false).sign,fpsr) else rounded (sum x y) fpsr := by
  rw [source_eq,expected]
  rcases a with ax|ax <;> rcases b with by'|by' <;>
    by_cases eq : (unpack x false).sign=(unpack y false).sign <;>
    simp [ax,by',eq,nanWord,specialWord,action,OperandBody.signValue]

theorem normal_kind {x} (h : Normal x) : (unpack x false).cls=.nonzero ∧ (unpack x false).sign=signField x := by
  simp [cases64,Nat.ne_of_gt h.1,Nat.ne_of_lt h.2]

theorem normal_source {x y} (a : Normal x) (b : Normal y) (fpsr : Nat) :
    source 0 x y fpsr=rounded (sum x y) fpsr := by
  simp [finite_form (Or.inr (normal_kind a).1) (Or.inr (normal_kind b).1) fpsr,(normal_kind a).1]

theorem zero_value {x} (h : (unpack x false).cls=.zero) : (unpack x false).value=0 := by
  rw [cases64] at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem accepted_fields {x : UInt64} {v : Value} (h : unpack64 x=some v) :
    v.sign=(unpack x false).sign ∧ ((unpack x false).cls=.zero ↔ v.magnitude=0) := by
  by_cases e : expField x=0
  · change (if expField x=0 then if fracField x=0 then some ⟨signField x,0⟩ else none
      else if expField x=2047 then none else some ⟨signField x,UnpackSource.normalMagnitude (expField x) (fracField x)⟩)=some v at h
    by_cases f : fracField x=0
    · simp [e,f] at h
      subst v
      simp [cases64,e,f]
    · simp [e,f] at h
  · have small := (finite_iff x).1 (accepted_value h).1
    have norm : Normal x := ⟨Nat.pos_of_ne_zero e,small⟩
    have id := Option.some.inj ((normal_operand x norm).symm.trans h)
    subst v
    have z := (magnitude_bounds x norm).1
    have positive := lt_of_lt_of_le (zpow_pos (by norm_num : (0:ℚ)<2) (-1022:ℤ)) z
    refine ⟨(normal_kind norm).2.symm,?_⟩
    simp [(normal_kind norm).1,positive.ne']

theorem old_round {r : ℚ} {w ix} (nonzero : r≠0)
    (ok : round64 (decide (r<0)) |r|=some (w,ix)) (fpsr : Nat) :
    rounded r fpsr=some (w,RegisterSource.inexactFPSR fpsr ix) := by
  have range := (range_iff_return _ _).2 ⟨_,ok⟩
  rcases (magnitude_characterization _ (abs_nonneg _)).1 range with z|⟨lo,hi⟩
  · exact (nonzero (abs_eq_zero.mp z)).elim
  obtain ⟨v,i,src,done⟩ := normal_round lo hi fpsr
  rw [RoundSource.round_agrees _ _ (abs_nonneg _),ok] at src
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj src)
  simpa [RegisterSource.inexact_eq,updateFPSR] using done

theorem standard_result {x y w ix} (old : sourceBinary .add x y=some (w,ix)) (fpsr : Nat) :
    source 0 x y fpsr=some (w,RegisterSource.inexactFPSR fpsr ix) := by
  rw [←binary_source_agrees,binary64] at old
  cases ax : unpack64 x with
  | none => simp [ax] at old
  | some u =>
    cases by' : unpack64 y with
    | none => simp [ax,by'] at old
    | some v =>
      have xu := accepted_value ax
      have yv := accepted_value by'
      obtain ⟨sx,zx⟩ := accepted_fields ax
      obtain ⟨sy,zy⟩ := accepted_fields by'
      simp only [ax,by',Option.bind_some] at old
      change calculate .add u v=some (w,ix) at old
      simp only [calculate,show decide ((.add:Operator)=.sub)=false from rfl,Bool.xor_false] at old
      change (let r := u.real+v.real
              round64 (if r=0 then u.sign && v.sign else decide (r<0)) |r|)=some (w,ix) at old
      have val : u.real+v.real=sum x y := by rw [xu.2,yv.2]; rfl
      dsimp only at old
      rw [val] at old
      rw [finite_form xu.1 yv.1 fpsr]
      by_cases sameZero : (unpack x false).cls=.zero ∧ (unpack y false).cls=.zero ∧ (unpack x false).sign=(unpack y false).sign
      · obtain ⟨xz,yz,ss⟩ := sameZero
        have zero : sum x y=0 := by simp [sum,zero_value xz,zero_value yz]
        simp only [xz,yz,ss,and_self,ite_true,zero,abs_zero,sx,sy,Bool.and_self,round64] at old ⊢
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj old)
        simp [RegisterSource.inexact_eq,updateFPSR]
      · rw [if_neg sameZero]
        by_cases zero : sum x y=0
        · have signs : (u.sign && v.sign)=false := by
            by_contra! yes
            obtain ⟨us,vs⟩ := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false yes)
            have s : u.real+v.real=0 := val.trans zero
            simp [Value.real,signed,us,vs] at s
            have un := unpack_magnitude_nonneg ax
            have vn := unpack_magnitude_nonneg by'
            exact sameZero ⟨zx.mpr (by linarith),zy.mpr (by linarith),by rw [←sx,←sy,us,vs]⟩
          simp only [zero,abs_zero,ite_true,signs,round64] at old
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj old)
          simp [zero,zero_round,RegisterSource.inexact_eq,updateFPSR,zeroBits]
        · rw [if_neg zero] at old
          exact old_round zero old fpsr

end RawAdd
