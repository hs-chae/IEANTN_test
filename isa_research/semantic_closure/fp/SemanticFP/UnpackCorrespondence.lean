import SemanticFP.UnpackSource

namespace SemanticFP.UnpackSource
open Arm

def expField (w : UInt64) := w.toNat/2^52%2048
def fracField (w : UInt64) := w.toNat%2^52
def signField (w : UInt64) := decide (2^63≤w.toNat)
def normalMagnitude (e f : Nat) : ℚ := pow2 ((e:ℤ)-1023)*(1+(f:ℚ)/2^52)
def subMagnitude (f : Nat) : ℚ := pow2 (-1022)*((f:ℚ)/2^52)

private theorem sign_read (w : UInt64) : w.toNat.testBit 63 = signField w := by
  have u : w.toNat < 2^64 := w.toNat_lt_size
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold signField
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem frac_pow (f : Nat) : (f:ℚ)*pow2 (-(52:ℤ)) = (f:ℚ)/2^52 := by
  simp only [pow2,zpow_neg,div_eq_mul_inv]
  rfl

/-- Complete postconditions of the parsed binary64 body, including the exceptional
values, signed-zero bit, both NaN kinds, and the input-denormal event. -/
theorem cases64 (w : UInt64) (fz : Bool) : unpack w fz =
    (let e := expField w
     let f := fracField w
     let sign := signField w
     if e=0 then
       if f=0 ∨ fz then ⟨.zero,sign,0,e,f,decide (f≠0)⟩
       else ⟨.nonzero,sign,signed sign (subMagnitude f),e,f,false⟩
     else if e=2047 then
       if f=0 then ⟨.infinity,sign,signed sign (pow2 1000000),e,f,false⟩
       else ⟨if f.testBit 51 then .qnan else .snan,sign,0,e,f,false⟩
     else ⟨.nonzero,sign,signed sign (normalMagnitude e f),e,f,false⟩) := by
  rw [unpack,callWrapper,program_eq]
  simp only [execute,binary64Program,Window.read,Nat.reduceAdd,Nat.reduceSub,Nat.reducePow,
    Nat.pow_zero,Nat.div_one,sign_read]
  change (let e := expField w
          let f := fracField w
          let s := signField w
          let v : Kind × ℚ × Bool :=
            if e=0 then
              if f=0 ∨ fz=true then (.zero,0,decide (f≠0))
              else (.nonzero,pow2 (-(1022:ℤ))*((f:ℚ)*pow2 (-(52:ℤ))),false)
            else if e=2047 then
              if f=0 then (.infinity,pow2 (1000000:ℤ),false)
              else (if f.testBit 51=true then .qnan else .snan,0,false)
            else (.nonzero,pow2 ((e:ℤ)-1023)*(1+(f:ℚ)*pow2 (-(52:ℤ))),false)
          ⟨v.1,s,if s=true then -v.2.1 else v.2.1,e,f,v.2.2⟩ : Outcome) = _
  simp only [normalMagnitude,subMagnitude,frac_pow]
  split_ifs <;> simp_all [signed]

theorem zero_status (w : UInt64) : (unpack w false).inputDenorm = false := by
  rw [cases64]
  dsimp only
  split_ifs <;> simp_all

theorem flush_event (w : UInt64) : (unpack w true).inputDenorm =
    decide (expField w=0 ∧ fracField w≠0) := by
  rw [cases64]
  dsimp only
  split_ifs <;> simp_all

private theorem normal_nonneg (e f : Nat) : 0 ≤ normalMagnitude e f := by
  apply mul_nonneg (zpow_nonneg (by norm_num) _)
  exact add_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (by norm_num))

private theorem mag_signed (s : Bool) (x : ℚ) (h : 0 ≤ x) : |signed s x| = x := by
  cases s <;> simp [signed,abs_of_nonneg h]

theorem project_zero (w : UInt64) : project (unpack w false) = unpack64 w := by
  rw [cases64]
  change project _ = if expField w=0 then
    (if fracField w=0 then some ⟨signField w,0⟩ else none)
    else if expField w=2047 then none else some ⟨signField w,normalMagnitude (expField w) (fracField w)⟩
  dsimp only
  by_cases he : expField w=0
  · by_cases hf : fracField w=0 <;> simp [he,hf,project]
  by_cases hi : expField w=2047
  · by_cases hf : fracField w=0 <;> cases hn : (fracField w).testBit 51 <;> simp [he,hi,hf,hn,project]
  simp [he,hi,project,mag_signed,normal_nonneg]

/-- The two signed real subnormal intervals lie strictly inside the smallest
normal binade. The sign bit remains available independently of the real value. -/
theorem subnormal_range (w : UInt64) (he : expField w=0) (hf : fracField w≠0) :
    (unpack w false).cls=.nonzero ∧
    0 < |(unpack w false).value| ∧ |(unpack w false).value| < pow2 (-1022) := by
  have fpos : 0 < (fracField w:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hf
  have fbound : (fracField w:ℚ) < 2^52 := by
    exact_mod_cast Nat.mod_lt w.toNat (show 0<2^52 by decide)
  have unit : (0:ℚ) < 2^52 := by norm_num
  have scale : 0 < pow2 (-1022) := zpow_pos (by norm_num) _
  have sp : 0 < subMagnitude (fracField w) := mul_pos scale (div_pos fpos unit)
  have su : subMagnitude (fracField w) < pow2 (-1022) := by
    unfold subMagnitude
    calc
      _ < pow2 (-1022) * 1 := mul_lt_mul_of_pos_left ((div_lt_one unit).2 fbound) scale
      _ = _ := mul_one _
  simp [cases64,he,hf,mag_signed,sp.le,sp,su]

theorem accepted_value {w : UInt64} {a : Value} (h : unpack64 w = some a) :
    ((unpack w false).cls=.zero ∨ (unpack w false).cls=.nonzero) ∧
    a.real = (unpack w false).value := by
  change (if expField w=0 then if fracField w=0 then some ⟨signField w,0⟩ else none
    else if expField w=2047 then none else some ⟨signField w,normalMagnitude (expField w) (fracField w)⟩) = some a at h
  by_cases he : expField w=0
  · by_cases hf : fracField w=0
    · simp [he,hf] at h
      subst a
      simp [cases64,he,hf,Value.real,signed]
    · simp [he,hf] at h
  · by_cases hi : expField w=2047
    · simp [he,hi] at h
    · simp [he,hi] at h
      subst a
      simp [cases64,he,hi,Value.real]

end SemanticFP.UnpackSource
