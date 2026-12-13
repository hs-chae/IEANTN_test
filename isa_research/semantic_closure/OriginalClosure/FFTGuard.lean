import OriginalClosure.FFTVisit

namespace OriginalClosure.FFTApplication
open FreshFP FreshFP.FFTCore SemanticFP
open OriginalClosure.FFTMask
set_option maxHeartbeats 1000000
set_option maxRecDepth 65536

/-- Arithmetic lemma independently derived in the round-two machine review. -/
theorem signedFinite (x : UInt64) :
    FreshFP.FFTCore.cond 13 (cmpFlags (clear x) maxFinite) =
      some (decide (x.toNat / 2^52 % 2048 ≠ 2047)) := by
  have hi : (clear x).toNat < 2^63 := by rw [clear_toNat]; exact Nat.mod_lt _ (by decide)
  have limit : maxFinite.toNat = 9218868437227405311 := rfl
  have less : (clear x - maxFinite).toNat ≥ 2^63 ↔ (clear x).toNat < maxFinite.toNat := by
    rw [UInt64.toNat_sub,limit]
    omega
  have zero : (clear x - maxFinite == 0) = decide ((clear x).toNat = maxFinite.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    rw [←UInt64.toNat_inj,UInt64.toNat_sub,limit]
    change ((_ % 2^64) = 0 ↔ _)
    omega
  have pack (n z c : Prop) [Decidable n] [Decidable z] [Decidable c] :
      FreshFP.FFTCore.cond 13 (((if n then 8 else 0) + (if z then 4 else 0) + (if c then 2 else 0)) + 0)
        = some (decide (z ∨ n)) := by
    by_cases hn : n <;> by_cases hz : z <;> by_cases hc : c <;>
      simp only [hn,hz,hc,↓reduceIte] <;> rfl
  dsimp only [cmpFlags]
  have pos : ¬ (maxFinite.toNat ≥ 2^63) := by decide
  simp only [Nat.not_le_of_lt hi, pos, decide_false, bne_self_eq_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, zero, decide_eq_true_eq]
  rw [pack]
  congr 2
  apply propext
  rw [←finite_iff,less]
  omega


private def memoryOnly (s t : S) : Prop := ∃ m, t = {s with mem := m}

private theorem mem_trans {s u t : S} (one : memoryOnly s u) (two : memoryOnly u t) : memoryOnly s t := by
  obtain ⟨m,rfl⟩ := one
  obtain ⟨k,rfl⟩ := two
  exact ⟨k,rfl⟩

private theorem put_frame {s t : S} {a v : UInt64} (step : putMem s a v = some t) :
    memoryOnly s t := by
  dsimp only [putMem] at step
  split at step
  · contradiction
  · exact ⟨_,(Option.some.inj step).symm⟩

private theorem q_frame (s t : S) (a : UInt64) (d : Nat)
    (step : memory vectorLayout s a d false .q = some t) : memoryOnly s t := by
  change (putMem s a s.lo[d]!).bind (fun u => putMem u (a+8) s.hi[d]!) = some t at step
  cases h : putMem s a s.lo[d]! with
  | none => simp [h] at step
  | some u =>
    rw [h] at step
    exact mem_trans (put_frame h) (put_frame (s := u) (a := a+8) (v := s.hi[d]!) step)

/-- Each successful offset STP writes four 64-bit lanes; every register,
    flag and all other non-memory fields of the successor are preserved. -/
private theorem pair_frame (s t : S) (d e : Nat) (offset : UInt64)
    (aligned : s.pc.toNat%4 = 0)
    (fetch : sourceTable[(s.pc-vectorLayout.im.textBase).toNat/4]?.join =
      some (.mem false .q d (some e) 31 (.imm offset) .offset))
    (ok : tick sourceTable s = some t) : memoryOnly {s with pc := s.pc+4} t := by
  let a := s.x[31]! + offset
  let start := {s with pc := s.pc+4}
  have pair : ((memory vectorLayout start a d false .q).bind
      (fun u => memory vectorLayout u (a+16) e false .q)) = some t := by
    have om : (Mode.offset == Mode.post) = false := rfl
    have oo : (Mode.offset == Mode.offset) = true := rfl
    have qq : (Bank.q == Bank.q) = true := rfl
    simpa [tick,tickIn,aligned,fetch,a,start,om,oo,qq] using ok
  cases h : memory vectorLayout start a d false .q with
  | none => simp [h] at pair
  | some u =>
    rw [h] at pair
    exact mem_trans (q_frame _ _ _ _ h) (q_frame u t (a+16) e pair)

theorem two_store_frame (s v t : S) (pc : s.pc = 0x210c14)
    (first : tick sourceTable s = some v) (second : tick sourceTable v = some t) :
    t.pc = 0x210c1c ∧ t.flags = s.flags := by
  have at14 : sourceTable[((0x210c14:UInt64)-vectorLayout.im.textBase).toNat/4]?.join =
      some (.mem false .q 2 (some 3) 31 (.imm 80) .offset) := by decide +kernel
  have at18 : sourceTable[((0x210c18:UInt64)-vectorLayout.im.textBase).toNat/4]?.join =
      some (.mem false .q 4 (some 1) 31 (.imm 112) .offset) := by decide +kernel
  have frame₁ := pair_frame s v 2 3 80 (by rw [pc]; decide) (by rw [pc]; exact at14) first
  have projection (a b : S) (h : memoryOnly a b) : b.pc = a.pc ∧ b.flags = a.flags := by
    obtain ⟨m,rfl⟩ := h; exact ⟨rfl,rfl⟩
  obtain ⟨vpc,vflags⟩ := projection _ _ frame₁
  have middle : v.pc = 0x210c18 := vpc.trans (by change s.pc + 4 = _; rw [pc]; rfl)
  have frame₂ := pair_frame v t 4 1 112 (by rw [middle]; decide) (by rw [middle]; exact at18) second
  obtain ⟨tpc,tflags⟩ := projection _ _ frame₂
  exact ⟨tpc.trans (by change v.pc + 4 = _; rw [middle]; rfl),tflags.trans vflags⟩

theorem branch_dispatch (s : S) (pc : s.pc = 0x210c1c) (x : UInt64)
    (flags : s.flags = cmpFlags (clear x) maxFinite) :
    tick sourceTable s = some {s with pc :=
      if x.toNat / 2^52 % 2048 ≠ 2047 then 0x210c28 else 0x210c20} := by
  have align : s.pc.toNat % 4 = 0 := by rw [pc]; decide
  have fetch : sourceTable[(s.pc-vectorLayout.im.textBase).toNat/4]?.join =
    some (.jump (some 13) false 12) := by rw [pc]; decide +kernel
  have fall : s.pc + 4 = 0x210c20 := pc ▸ rfl
  have take : s.pc + 12 = 0x210c28 := pc ▸ rfl
  by_cases exc : x.toNat / 4503599627370496 % 2048 = 2047 <;>
    simp [tick,tickIn,align,fetch,flags,signedFinite,fall,take,exc]

end OriginalClosure.FFTApplication
