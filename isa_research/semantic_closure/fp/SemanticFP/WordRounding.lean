import SemanticFP.Nearest
import SemanticFP.UnpackCorrespondence

namespace SemanticFP
open Arm NormalizeSource

private theorem unpack_packed (s : Bool) (b f : Nat) (hb : 0<b) (hu : b<2047) (hf : f<2^52) :
    unpack64 (((if s then 2^63 else 0)+b*2^52+f).toUInt64) =
    some ⟨s,pow2 ((b:ℤ)-1023)*(1+(f:ℚ)/2^52)⟩ := by
  let n := (if s then 2^63 else 0)+b*2^52+f
  have word : n < 2^64 := by dsimp [n]; cases s <;> simp <;> omega
  have exponentBits : n/2^52%2048=b := by dsimp [n]; cases s <;> simp <;> omega
  have frac : n%2^52=f := by dsimp [n]; cases s <;> simp <;> omega
  have sign : decide (2^63≤n)=s := by
    dsimp [n]; cases s <;> simp <;> omega
  change unpack64 n.toUInt64=_
  have actual : n.toUInt64.toNat=n := by
    change (UInt64.ofNat n).toNat=n
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt word]
  simp only [unpack64,actual,exponentBits,frac,sign,Nat.ne_of_gt hb,Nat.ne_of_lt hu,ite_false]

private theorem mantissa_bounds (u : ℚ) (lo : (2:ℚ)^52≤u) (hi : u<(2:ℚ)^53) :
    2^52 ≤ roundMantissa u ∧ roundMantissa u ≤ 2^53 := by
  have nn : 0≤u := le_trans (by norm_num) lo
  have ql : 2^52 ≤ ⌊u⌋₊ := (Nat.le_floor_iff nn).2 (by exact_mod_cast lo)
  have qh : ⌊u⌋₊ < 2^53 := (Nat.floor_lt nn).2 (by exact_mod_cast hi)
  rw [mantissa_formula]
  dsimp only
  split_ifs <;> omega

/-- Decode the actual output word, including the carry into the next exponent.
Both the integer significand and the local ulp are from the certified source loops. -/
theorem rounded_word_value (s : Bool) (m : ℚ) (hm : 0<m) (w : UInt64) (ix : Bool)
    (success : RoundSource.fromDefault s m = some (w,ix)) :
    let e := exponent m
    let q := roundMantissa ((m / pow2 e) * 2^52)
    unpack64 w = some ⟨s,cell e q⟩ := by
  let e := exponent m
  let u := (m / pow2 e)*2^52
  let q := roundMantissa u
  change unpack64 w = some ⟨s,cell e q⟩
  have run := normalization_total m hm
  obtain ⟨a,b,up,down⟩ := run
  rw [program_eq] at up down
  obtain ⟨ml,mh⟩ := ((second_iff ..).1 down).interval ((first_iff ..).1 up).end_ge
  change 1 ≤ m / pow2 e at ml
  change m / pow2 e < 2 at mh
  obtain ⟨ql,qu⟩ := mantissa_bounds u (by dsimp [u]; linarith) (by dsimp [u]; linarith)
  change 2^52≤q at ql
  change q≤2^53 at qu
  rw [RoundSource.round_agrees _ _ hm.le] at success
  simp only [round64,hm.ne',ite_false] at success
  change (if e < -1022 ∨ 1023<e then none else
    let adv := q=2^53
    let b := e+1023+(if adv then 1 else 0)
    if b≥2047 then none else some (((if s then 2^63 else 0)+b.toNat*2^52+((if adv then q/2 else q)%2^52)).toUInt64,
      decide (u≠(⌊u⌋₊:ℕ)))) = some (w,ix) at success
  split at success
  · contradiction
  rename_i bound
  by_cases carry : q=2^53
  · simp only [carry,ite_true] at success
    split at success
    · contradiction
    rename_i finite
    have hw := congrArg Prod.fst (Option.some.inj success)
    dsimp only at hw
    subst w
    rw [unpack_packed _ _ _ (by omega) (by omega) (by decide)]
    have be : (↑(e+1023+1).toNat:ℤ)-1023=e+1 := by omega
    rw [be,carry]
    change some (Value.mk s (pow2 (e+1)*(1+(0:ℚ)/2^52))) = some (Value.mk s (cell e (2^53)))
    rw [show cell e (2^53) = pow2 (e+1) by unfold cell pow2; rw [zpow_add_one₀ (by decide)]; push_cast; ring]
    simp
  · simp only [carry,ite_false,add_zero] at success
    split at success
    · contradiction
    rename_i finite
    have hw := congrArg Prod.fst (Option.some.inj success)
    dsimp only at hw
    subst w
    rw [unpack_packed _ _ _ (by omega) (by omega) (Nat.mod_lt _ (by decide))]
    have be : (↑(e+1023).toNat:ℤ)-1023=e := by omega
    rw [be]
    have qsum : q%2^52+2^52=q := by omega
    have qc : ((q%2^52:ℕ):ℚ)+2^52=q := by exact_mod_cast qsum
    unfold cell
    rw [← qc]
    congr 2
    ring

private theorem positive_abs (s : Bool) (x : ℚ) (h : 0≤x) : |signed s x|=x := by
  cases s <;> simp [signed,abs_of_nonneg h]

private theorem normal_cell (e f : Nat) :
    UnpackSource.normalMagnitude e f = cell ((e:ℤ)-1023) (2^52+f) := by
  unfold UnpackSource.normalMagnitude cell
  push_cast; ring

/-- For every successful nonzero operation of the certified restricted helper,
the *decoded returned word* minimizes absolute error against every other finite
binary64 word. Competitors include both signs, both zeros and all subnormals. -/
theorem returned_word_is_nearest (s : Bool) (m : ℚ) (hm : 0<m) (w : UInt64) (ix : Bool)
    (h : RoundSource.fromDefault s m=some (w,ix)) (other : UInt64)
    (finiteOther : (UnpackSource.unpack other false).cls=.zero ∨ (UnpackSource.unpack other false).cls=.nonzero) :
    |signed s m - (UnpackSource.unpack w false).value| ≤
      |signed s m - (UnpackSource.unpack other false).value| := by
  let e := exponent m
  let q := roundMantissa ((m/pow2 e)*2^52)
  have val : unpack64 w = some ⟨s,cell e q⟩ := rounded_word_value s m hm w ix h
  have returned := (UnpackSource.accepted_value val).2
  change signed s (cell e q) = _ at returned
  rw [←returned]
  have common : |signed s m - signed s (cell e q)| = |m-cell e q| := by
    cases s
    · rfl
    · change |-m - -(cell e q)|=_
      rw [show -m - -(cell e q) = -(m-cell e q) by ring,abs_neg]
  rw [common]
  have last : abs (m - abs (UnpackSource.unpack other false).value) ≤
      |signed s m - (UnpackSource.unpack other false).value| := by
    simpa only [positive_abs s m hm.le] using
      abs_abs_sub_abs_le_abs_sub (signed s m) (UnpackSource.unpack other false).value
  apply le_trans _ last
  have run := normalization_total m hm
  have mpos : pow2 (-1022) ≤ m := by
    have above : -1022 ≤ exponent m := by
      by_contra! bad
      rw [RoundSource.round_agrees _ _ hm.le] at h
      simp [round64,hm.ne',bad] at h
    exact (zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) above).trans
      (Int.zpow_log_le_self (b:=2) (by decide) hm)
  have edge := nearest_all_normal_binades run (-1022) (2^52) (by omega) (by decide)
  change |m-cell e q| ≤ |m-cell (-1022) (2^52)| at edge
  have minval : cell (-1022) (2^52) = pow2 (-1022) := by unfold cell; push_cast; ring
  rw [minval,abs_of_nonneg (sub_nonneg.mpr mpos)] at edge
  by_cases zero : UnpackSource.expField other=0
  · have small : |(UnpackSource.unpack other false).value| ≤ pow2 (-1022) := by
      by_cases frac : UnpackSource.fracField other=0
      · simp [UnpackSource.cases64,zero,frac]
        exact zpow_nonneg (by norm_num) _
      · exact (UnpackSource.subnormal_range other zero frac).2.2.le
    rw [abs_of_nonneg (sub_nonneg.mpr (small.trans mpos))]
    linarith
  by_cases inf : UnpackSource.expField other=2047
  · by_cases f : UnpackSource.fracField other=0 <;> cases n : (UnpackSource.fracField other).testBit 51 <;>
      simp [UnpackSource.cases64,inf,f,n] at finiteOther
  let f := UnpackSource.fracField other
  have fmax : f<2^52 := Nat.mod_lt _ (by decide)
  have k := nearest_all_normal_binades run ((UnpackSource.expField other:ℤ)-1023) (2^52+f)
    (by omega) (by omega)
  have nonneg : 0 ≤ UnpackSource.normalMagnitude (UnpackSource.expField other) f := by
    rw [normal_cell]
    unfold cell
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (zpow_nonneg (by norm_num) _) (by norm_num))
  simp only [UnpackSource.cases64,zero,inf,ite_false]
  rw [positive_abs _ _ nonneg,normal_cell]
  exact k

/-- When the unrounded scaled mantissa is precisely halfway between adjacent
integers, the actual returned 64-bit word has an even least-significant bit. -/
theorem returned_word_tie_even (s : Bool) (m : ℚ) (hm : 0<m) (w : UInt64) (ix : Bool)
    (h : RoundSource.fromDefault s m=some (w,ix))
    (half : let u : ℚ := (m/pow2 (exponent m))*2^52; u-(⌊u⌋₊:ℕ)=1/2) : w.toNat%2=0 := by
  let e := exponent m
  let u := (m/pow2 e)*2^52
  let q := roundMantissa u
  have hu : 0≤u := mul_nonneg (div_nonneg hm.le (zpow_nonneg (by norm_num) _)) (by norm_num)
  have even : q%2=0 := (nearest_even_grid u hu).2 half
  have low (b f : Nat) (hf : f%2=0) :
      (((if s then 2^63 else 0)+b*2^52+(f%2^52)).toUInt64).toNat%2=0 := by
    change (UInt64.ofNat _).toNat%2=0
    rw [UInt64.toNat_ofNat']
    cases s <;> simp <;> omega
  rw [RoundSource.round_agrees _ _ hm.le] at h
  simp only [round64,hm.ne',ite_false] at h
  change (if e < -1022 ∨ 1023<e then none else
    let adv := q=2^53
    let b := e+1023+(if adv then 1 else 0)
    if b≥2047 then none else some (((if s then 2^63 else 0)+b.toNat*2^52+((if adv then q/2 else q)%2^52)).toUInt64,
      decide (u≠(⌊u⌋₊:ℕ)))) = some (w,ix) at h
  split at h
  · contradiction
  by_cases carry : q=2^53
  · simp only [carry,ite_true] at h
    split at h
    · contradiction
    have hw := congrArg Prod.fst (Option.some.inj h)
    dsimp only at hw
    rw [←hw]
    exact low _ _ (by decide)
  · simp only [carry,ite_false,add_zero] at h
    split at h
    · contradiction
    have hw := congrArg Prod.fst (Option.some.inj h)
    dsimp only at hw
    rw [←hw]
    exact low _ _ even

end SemanticFP
