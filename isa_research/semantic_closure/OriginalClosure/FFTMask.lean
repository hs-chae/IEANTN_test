import OriginalClosure.Periodic
import FreshFP.FFTCore
import Arm64.Trusted.ISA.Eval

namespace OriginalClosure.FFTMask
open Arm64 FreshFP.FFTCore
set_option maxRecDepth 65536

/-- The integer magnitude test in the strict vector FFTW caller. -/
abbrev raw := 0x9240f908#32
abbrev mask := 0x7fffffffffffffff#64
abbrev site : UInt64 := 0x210c0c
abbrev clear (x : UInt64) := x &&& 0x7fffffffffffffff

theorem native_decode : Arm64.decode raw = some (.logicalImm .W64 .AND (.gpr 8) (.gpr 8) mask) := by
  have h := Logical.normalized_action 1 0 1 0 62 8 8 (by decide)
  exact h

theorem native_action [VmMeta V] (s : CpuState O V) :
    (Arm64.decode raw).map (fun i => execInstPure i s) =
      some ((s.writeReg .W64 (.gpr 8) ((s.readReg .W64 (.gpr 8)) &&& mask)).advancePC) := by
  rw [native_decode]
  rfl

theorem own_decode : FreshFP.FFTCore.decode raw.toNat = some (.alu .mask 8 8 (.inl 0x7fffffffffffffff) false) := by
  decide +kernel

theorem table_fetched : sourceTable[(site-vectorLayout.im.textBase).toNat/4]?.join =
    FreshFP.FFTCore.decode raw.toNat := by decide +kernel

theorem own_step (s : S) (pc : s.pc = site) :
    tick sourceTable s = some (xw {s with pc := s.pc+4} 8 (clear (xr s 8))) := by
  have aligned : s.pc.toNat % 4 = 0 := by rw [pc]; decide
  have fetch := table_fetched
  rw [own_decode,←pc] at fetch
  have op : (Alu.mask == Alu.subs) = false := rfl
  simp [tick, tickIn, aligned, fetch, clear, op]

theorem clear_toNat (x : UInt64) : (clear x).toNat = x.toNat % 2^63 := by
  change x.toNat &&& (2^63-1) = _
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 63

/-- The actual constant in X21 is the largest finite positive binary64
    encoding. The integer comparison tests finiteness for every payload,
    including signed zeros, subnormals, both infinities and all NaNs. -/
theorem finite_iff (x : UInt64) :
    (clear x).toNat ≤ 0x7fefffffffffffff ↔ x.toNat / 2^52 % 2048 ≠ 2047 := by
  rw [clear_toNat]
  omega

/-- Unsigned HI can be recovered from the flags independently of N and V. -/
theorem cmp_hi (x y : UInt64) : cond 8 (cmpFlags x y) = some (decide (y < x)) := by
  have z : (x-y == 0) = (x == y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have hb : x.toBitVec - y.toBitVec = 0 := congrArg UInt64.toBitVec h
      exact UInt64.toBitVec_inj.mp (by simpa using BitVec.sub_eq_iff_eq_add.mp hb)
    · rintro rfl; exact UInt64.sub_self _
  dsimp only [cmpFlags]
  rw [z]
  have packed (n eq c v : Prop) [Decidable n] [Decidable eq] [Decidable c] [Decidable v] :
      cond 8 (((if n then 8 else 0) + (if eq then 4 else 0) + (if c then 2 else 0)) +
        (if v then 1 else 0)) = some (decide (c ∧ ¬eq)) := by
    by_cases hn : n <;> by_cases hq : eq <;> by_cases hc : c <;> by_cases hv : v <;>
      simp only [hn,hq,hc,hv,↓reduceIte] <;> rfl
  rw [packed]
  congr 2
  apply propext
  simp only [beq_iff_eq,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,← UInt64.toNat_inj]
  omega

abbrev maxFinite : UInt64 := 0x7fefffffffffffff

theorem comparison_state (s : S) (pc : s.pc = site) (size : 21 < s.x.size) (limit : xr s 21 = maxFinite) :
    ∃ t, trace sourceTable 2 s = some t ∧
      t.pc = 0x210c14 ∧ t.flags = cmpFlags (clear (xr s 8)) maxFinite := by
  let u := xw {s with pc := s.pc+4} 8 (clear (xr s 8))
  have first : tick sourceTable s = some u := own_step s pc
  have upc : u.pc = 0x210c10 := by simp [u,xw,pc]; rfl
  have fetch : sourceTable[(u.pc-vectorLayout.im.textBase).toNat/4]?.join =
      some (.alu .subs 31 8 (.inr 21) false) := by rw [upc]; decide +kernel
  have align : u.pc.toNat % 4 = 0 := by rw [upc]; decide
  have held : xr u 21 = maxFinite := by
    change (s.x.set! 8 _)[21]! = maxFinite
    rw [Array.getElem!_set!_ne _ _ _ _ (by decide)]
    exact limit
  have arg : xr u 8 = clear (xr s 8) := by
    have h : 8 < s.x.size := by omega
    exact Array.getElem!_set!_self s.x 8 _ h
  let t := {u with pc := u.pc+4, flags := cmpFlags (xr u 8) (xr u 21)}
  have next : tick sourceTable u = some t := by
    have op : (Alu.subs == Alu.subs) = true := rfl
    simp [t,tick,tickIn,align,fetch,xw,op]
  refine ⟨t, ?_, ?_⟩
  · change (tick sourceTable s).bind _ = some t
    rw [first]
    change (tick sourceTable u).bind _ = some t
    rw [next]; rfl
  · constructor
    · change u.pc+4 = _
      rw [upc]; rfl
    · change cmpFlags (xr u 8) (xr u 21) = _
      rw [arg,held]

theorem two_ticks (s : S) (pc : s.pc = site) (size : 21 < s.x.size) (limit : xr s 21 = maxFinite) :
    ∃ t, trace sourceTable 2 s = some t ∧
      cond 8 t.flags = some (decide ((xr s 8).toNat / 2^52 % 2048 = 2047)) := by
  obtain ⟨t,steps,_,flag⟩ := comparison_state s pc size limit
  refine ⟨t,steps,?_⟩
  rw [flag,cmp_hi]
  congr 2
  rw [UInt64.lt_iff_toNat_lt]
  have h := finite_iff (xr s 8)
  apply propext
  change 0x7fefffffffffffff < _ ↔ _
  omega

end OriginalClosure.FFTMask
