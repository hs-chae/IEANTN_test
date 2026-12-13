import SemanticFP.Arithmetic

namespace SemanticFP
open Arm FreshFP.Float64

private def mag (t : ℕ) : ℚ :=
  if t / 2^52 = 0 then 0 else
    pow2 ((t/2^52:ℕ)- (1023:ℤ)) * (1 + (t%2^52:ℕ)/(2^52 : ℚ))

private theorem mag_interval (t : ℕ) (h : t / 2^52 ≠ 0) :
    pow2 ((t/2^52:ℕ)-(1023:ℤ)) ≤ mag t ∧
    mag t < pow2 ((t/2^52:ℕ)-(1023:ℤ)+1) := by
  let e := ((t/2^52:ℕ)-(1023:ℤ))
  change pow2 e ≤ _ ∧ _ < pow2 (e+1)
  have pos : 0 < pow2 e := by unfold pow2; positivity
  have lo : (0:ℚ) ≤ (t%2^52 : ℕ) := by positivity
  have hi : (t%2^52:ℕ) < (2^52 : ℚ) := by exact_mod_cast Nat.mod_lt t (by decide : 0 < 2^52)
  simp only [mag,h,ite_false]
  change pow2 e ≤ pow2 e * _ ∧ pow2 e * _ < pow2 (e+1)
  have step : pow2 (e+1) = pow2 e * 2 := zpow_add_one₀ (by decide) _
  rw [step]
  constructor
  · have hh : 1 ≤ (1+(t%2^52:ℕ)/(2^52:ℚ)) := by linarith [show (0:ℚ) ≤ (t%2^52:ℕ)/(2^52:ℚ) by positivity]
    simpa using mul_le_mul_of_nonneg_left hh pos.le
  · have fr : ((t%2^52 : ℕ):ℚ)/2^52 < 1 := (div_lt_one (by norm_num)).2 hi
    exact mul_lt_mul_of_pos_left (by linarith) pos

private theorem mag_nonneg (t : ℕ) : 0 ≤ mag t := by
  unfold mag; split <;> first | rfl | unfold pow2; positivity

private theorem mag_zero (t : ℕ) (good : t = 0 ∨ 2^52 ≤ t) : mag t = 0 ↔ t = 0 := by
  obtain rfl|h := good
  · simp [mag]
  have ee : t/2^52 ≠ 0 := by omega
  have lo := (mag_interval t ee).1
  have p : 0 < pow2 ((t/2^52:ℕ)-(1023:ℤ)) := by unfold pow2; positivity
  constructor <;> intro H
  · linarith
  · omega

private theorem mag_mono {t u : ℕ} (gt : t = 0 ∨ 2^52 ≤ t)
    (gu : u = 0 ∨ 2^52 ≤ u) (lt : t < u) : mag t < mag u := by
  have eu : u / 2^52 ≠ 0 := by omega
  obtain rfl|ht := gt
  · simp only [mag,Nat.zero_div,ite_true]
    simp only [eu,ite_false,pow2]; positivity
  have et : t/2^52 ≠ 0 := by omega
  by_cases same : t/2^52 = u/2^52
  · have fr : t%2^52 < u%2^52 := by omega
    simp only [mag,same,eu,ite_false]
    apply mul_lt_mul_of_pos_left _ (by unfold pow2; positivity)
    have ff : ((t%2^52:ℕ):ℚ) < (u%2^52:ℕ) := by exact_mod_cast fr
    exact add_lt_add_right (div_lt_div_of_pos_right ff (by norm_num : 0 < (2:ℚ)^52)) _
  · have exp : ((t/2^52:ℕ)-(1023:ℤ))+1 ≤ ((u/2^52:ℕ)-(1023:ℤ)) := by omega
    have exp' : pow2 (((t/2^52:ℕ)-(1023:ℤ))+1) ≤ pow2 ((u/2^52:ℕ)-(1023:ℤ)) :=
      zpow_le_zpow_right₀ (by decide : (1:ℚ) ≤ 2) exp
    exact (mag_interval t et).2.trans_le (exp'.trans (mag_interval u eu).1)

private def key (w : UInt64) := w.toNat % 2^63
private def sign (w : UInt64) := decide (2^63 ≤ w.toNat)

private theorem unpack_view (w : UInt64) (a : Dyad) (h : unpack w = some a) :
    (key w = 0 ∨ 2^52 ≤ key w) ∧ a.negative = sign w ∧
    (a.sig = 0 ↔ key w = 0) ∧ (DyadValue a).magnitude = mag (key w) := by
  let n := w.toNat
  let e := n / 2^52 % 2048
  let f := n % 2^52
  have kd : key w / 2^52 = e := by dsimp [key,e,n]; omega
  have km : key w % 2^52 = f := by dsimp [key,f,n]; omega
  have s : (n / 2^63 != 0) = sign w := by
    apply Bool.eq_iff_iff.mpr
    simp only [sign,bne_iff_ne,decide_eq_true_eq]
    dsimp [n]; omega
  have ref := unpack_eq_reference w
  rw [h] at ref
  change (if e == 2047 then none else if e == 0 then
    if f == 0 then some ⟨n/2^63 != 0,0,0⟩ else none
    else some ⟨n/2^63 != 0,2^52+f,(e:ℤ)-1075⟩) = some a at h
  by_cases top : e = 2047
  · simp [top] at h
  by_cases z : e = 0
  · by_cases fz : f = 0
    · have k : key w = 0 := by omega
      simp only [beq_iff_eq,top,z,fz,ite_false,ite_true,Option.some.injEq] at h
      simp at h
      subst a
      simp [k,mag,DyadValue]; exact s
    · simp [top,z,fz] at h
  have k : 2^52 ≤ key w := by omega
  have az : key w ≠ 0 := by omega
  have sig := h
  simp only [beq_iff_eq,top,z,ite_false,Option.some.injEq] at sig
  refine ⟨Or.inr k,?_,?_,?_⟩
  · simpa [← sig] using s
  · rw [←sig]; simp [az]
  · have val : some (DyadValue a) = some ⟨sign w,
        pow2 ((e:ℤ)-1023) * (1+(f:ℚ)/2^52)⟩ := by
      change some (DyadValue a) = (if e=0 then _ else if e=2047 then _ else _) at ref
      rw [if_neg z,if_neg top] at ref
      exact ref
    have mm := congrArg Value.magnitude (Option.some.inj val)
    simpa only [mag,kd,km,z,ite_false] using mm

theorem compare_eq_reference (x y : UInt64) :
    FreshFP.Float64.compare x y = compare64 x y := by
  unfold FreshFP.Float64.compare compare64
  rw [← unpack_eq_reference,← unpack_eq_reference]
  cases ha : unpack x with
  | none => simp
  | some a =>
    cases hb : unpack y with
    | none => simp
    | some b =>
      obtain ⟨gx,ax,zx,mx⟩ := unpack_view x a ha
      obtain ⟨gy,by_,zy,my⟩ := unpack_view y b hb
      have axv : (DyadValue a).real = signed (sign x) (mag (key x)) := by
        simp only [Value.real,mx]; rw [show (DyadValue a).sign = a.negative from rfl,ax]
      have byv : (DyadValue b).real = signed (sign y) (mag (key y)) := by
        simp only [Value.real,my]; rw [show (DyadValue b).sign = b.negative from rfl,by_]
      have nx := x.toNat_lt_size
      have ny := y.toNat_lt_size
      change x.toNat < 2^64 at nx
      change y.toNat < 2^64 at ny
      have zmx := mag_zero _ gx
      have zmy := mag_zero _ gy
      have ltxy := mag_mono gx gy
      have ltyx := mag_mono gy gx
      have nnx := mag_nonneg (key x)
      have nny := mag_nonneg (key y)
      have keyrel (v : UInt64) : v.toNat = (if sign v then 2^63 else 0) + key v := by
        have bv := v.toNat_lt_size
        change v.toNat < 2^64 at bv
        by_cases hv : 2^63 ≤ v.toNat <;> simp only [sign,hv,decide_true,decide_false,
          Bool.false_eq_true,ite_false,ite_true,key] <;> omega
      have kxb : key x < 2^63 := Nat.mod_lt _ (by decide)
      have kyb : key y < 2^63 := Nat.mod_lt _ (by decide)
      have kx := keyrel x
      have ky := keyrel y
      change (if x == y || (a.sig == 0 && b.sig == 0) then some 6
        else some (if (if a.negative != b.negative then a.negative else
            if a.negative then decide (x > y) else decide (x < y)) then 8 else 2)) =
        some (if (DyadValue a).real = (DyadValue b).real then 6
          else if (DyadValue a).real < (DyadValue b).real then 8 else 2)
      rw [ax,by_,axv,byv]
      simp only [beq_iff_eq, Bool.or_eq_true,Bool.and_eq_true, zx,zy,
        UInt64.lt_iff_toNat_lt,show x = y ↔ x.toNat=y.toNat from UInt64.toNat_inj.symm]
      cases sx : sign x <;> cases sy : sign y <;>
        simp [sx,sy,signed] at kx ky ⊢ <;>
        split_ifs <;> first | rfl | exfalso; grind

end SemanticFP
