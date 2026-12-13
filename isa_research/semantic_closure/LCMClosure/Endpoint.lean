import LCMClosure.Reference
import ISAConsumer.Result
import ASLLang.FirstReturn

namespace LCMClosure
open Arm64 BinaryLCM

private theorem readback_agrees (t : Cpu) :
    Reference.readback (Reference.project t) = FreshA64.Application.readback (FreshTransfer.project t) := by
  rw [Reference.readback_project]
  unfold BinaryLCM.readback FreshA64.Application.readback
  apply List.map_congr_left
  intro k _
  have eq := FreshTransfer.read64_bytes t.mem (BinaryLCM.slot k)
  have word : UInt64.ofBitVec (BinaryLCM.slot k) = FreshA64.Application.slot k := by
    simp only [BinaryLCM.slot, FreshA64.Application.slot, Nat.toUInt64, UInt64.ofNat_add]
    rfl
  rw [word] at eq
  exact congrArg BitVec.toNat eq.symm

theorem represents_entry (d : Cpu) (h : BinaryLCM.ValidEntry d) :
    FreshA64.Application.Entry (FreshTransfer.project d) ∧ FreshTransfer.Grants d.mem := by
  constructor
  · refine ⟨congrArg UInt64.ofBitVec h.pc,?_,congrArg UInt64.ofBitVec h.x0,
      congrArg UInt64.ofBitVec h.x1,congrArg UInt64.ofBitVec h.x2,
      congrArg UInt64.ofBitVec h.x3,congrArg UInt64.ofBitVec h.x4,congrArg UInt64.ofBitVec h.lr⟩
    intro i
    apply UInt32.toBitVec_inj.mp
    change (FreshA64.fetch (FreshTransfer.bytes d.mem) (FreshTransfer.site i)).toBitVec = _
    rw [← FreshTransfer.fetch_bytes d.mem (FreshTransfer.site i).toBitVec, sites]
    rw [(Reference.codeImage_entry h).words i, ← words i, FreshTransfer.words_match]
  · exact ⟨fun i => (sites i) ▸ h.execute i, fun k => (slots k) ▸ h.writable k⟩

/-- This reference result exposes the actual stopping execution and its byte readback.
    Every admitted ASL caller may have different scratch registers, flags and old output. -/
abbrev Buffer (f : Reference.State → Option Reference.State) (a : Reference.State) : Prop :=
    ∃ t : Reference.State,
      Reference.FirstReturn f t (some a) ∧
      Reference.readback t = FreshA64.Application.expected ∧
      t.readX 0 = 454#64 ∧ t.sp = a.sp ∧ t.vregs = a.vregs ∧
      t.fpsr = a.fpsr ∧ t.dit = a.dit ∧ t.tpidrEl0 = a.tpidrEl0 ∧
      t.mem.protection = a.mem.protection ∧
      (∀ q : BitVec 64, q.toNat < 0x420008 ∨ 0x420008+3632 ≤ q.toNat →
        t.mem.byte q = a.mem.byte q)

theorem buffer_from_flow (f : Reference.State → Option Reference.State) (flow : Flow f)
    (a : Reference.State) (valid : Reference.ValidEntry a) : Buffer f a := by
  let d := Reference.realize a
  have hd : Reference.project d = a := Reference.project_realize _
  obtain ⟨entry,grant⟩ := represents_entry d (Reference.valid_realize valid)
  obtain ⟨b,ret⟩ := FreshA64.Application.machine_returns _ entry
  have path := FreshTransfer.path_from_application ret.path ret.pc entry.2.1
  obtain ⟨t,first,final,extra,permissions⟩ := flow path d rfl grant
  have sr : FreshA64.Application.Returned (FreshTransfer.project d) (FreshTransfer.project t) :=
    final.symm ▸ ret
  rw [← hd]
  refine ⟨Reference.project t,first,(readback_agrees t).trans sr.buffer,
    congrArg UInt64.toBitVec sr.count,congrArg UInt64.toBitVec sr.sp,?_,?_,?_,?_,?_,?_⟩
  · funext i
    simpa [FreshTransfer.project,Arm64.VRegFile.read,Reference.project] using congrFun sr.simd i.toNat
  · exact congrArg (fun p => p.2.2.1) extra
  · exact congrArg (fun p => p.2.2.2.1) extra
  · exact congrArg (fun p => p.2.1) extra
  · funext q
    exact congrArg (Option.map Reference.projectionProtection) (congrFun permissions q)
  · intro q hq
    exact congrArg UInt8.toBitVec (sr.frame (UInt64.ofBitVec q) hq)

theorem reference_buffer (a : Reference.State) (valid : Reference.ValidEntry a) :
    ∃ t : Reference.State,
      Reference.FirstReturn AslClosure.tick t (some a) ∧
      Reference.readback t = FreshA64.Application.expected ∧
      t.readX 0 = 454#64 ∧ t.sp = a.sp ∧ t.vregs = a.vregs ∧
      t.fpsr = a.fpsr ∧ t.dit = a.dit ∧ t.tpidrEl0 = a.tpidrEl0 ∧
      t.mem.protection = a.mem.protection ∧
      (∀ q : BitVec 64, q.toNat < 0x420008 ∨ 0x420008+3632 ≤ q.toNat →
        t.mem.byte q = a.mem.byte q) :=
  buffer_from_flow AslClosure.tick follow a valid

def SourceCover (t : Reference.State) : Prop :=
  ∀ {x : ℝ}, 3273 ≤ x → x < 89693 →
    ∃ p ∈ Reference.readback t, Nat.Prime p ∧ x < p ∧ (p : ℝ) < x + x / 125

abbrev Certified (f : Reference.State → Option Reference.State) (a : Reference.State) : Prop :=
    ∃ t bound, Reference.runCall f bound (some a) = some t ∧
      t.pc = 0x410020#64 ∧ SourceCover t ∧
      (∀ path : Nat → Reference.State, path 0 = a →
        (∀ k, (path k).pc ≠ 0x410020#64 →
          f (path k) = some (path (k+1))) →
        ∃ k ≤ bound, path k = t)

theorem certify_buffer (f : Reference.State → Option Reference.State) (a : Reference.State)
    (buffer : Buffer f a) : Certified f a := by
  obtain ⟨t,first,buffer,_⟩ := buffer
  obtain ⟨bound,done⟩ := first.terminates
  have pc {o : Option Reference.State} (h : Reference.FirstReturn f t o) :
      t.pc = 0x410020#64 := by induction h with | here h => exact h | step _ _ _ ih => exact ih
  refine ⟨t,bound,done,pc first,?_,?_⟩
  · apply BinaryLCM.covered_of_returned (Reference.readback t)
    rw [buffer]; exact ISAConsumer.expected_checked
  · intro path start followPath
    have h := LanguageReference.path_hits_return f path followPath bound 0 t
    obtain ⟨k,_,hk,eq,_⟩ := h (start.symm ▸ done)
    exact ⟨k,by simpa using hk,eq⟩

theorem certified_execution (a : Reference.State) (valid : Reference.ValidEntry a) :
    ∃ t bound, Reference.runCall AslClosure.tick bound (some a) = some t ∧
      t.pc = 0x410020#64 ∧ SourceCover t ∧
      (∀ path : Nat → Reference.State, path 0 = a →
        (∀ k, (path k).pc ≠ 0x410020#64 →
          AslClosure.tick (path k) = some (path (k+1))) →
        ∃ k ≤ bound, path k = t) :=
  certify_buffer AslClosure.tick a (reference_buffer a valid)

/-- The finite provider is constructed from the memory returned by the checked source
    execution. Dusart is the explicit analytic hypothesis for the historical surplus. -/
theorem quantitative_from_result (f : Reference.State → Option Reference.State)
    {a : Reference.State} (cert : Certified f a) (hd : Dusart2018.v1.proposition_5_4)
    (n : ℕ) (hn : 10712529 ≤ n) : ISAConsumer.HistoricalBound n := by
  obtain ⟨_,_,_,_,cover,_⟩ := cert
  have finite : BinaryLCM.FiniteCover := by
    intro x lo hi
    obtain ⟨p,_,h⟩ := cover lo hi
    exact ⟨p,h⟩
  obtain ⟨m,hm,gain⟩ := BinaryLCM.quantitative_of_finite finite hd n hn
  refine ⟨m,?_,hm,gain⟩
  by_contra! hz
  have : m = 0 := by omega
  subst m
  simp only [ArithmeticFunction.map_zero,Nat.cast_zero] at gain
  exact (not_lt_of_ge (by positivity)) gain

theorem quantitative (hd : Dusart2018.v1.proposition_5_4) (n : ℕ) (hn : 10712529 ≤ n) :
    ISAConsumer.HistoricalBound n :=
  quantitative_from_result AslClosure.tick (certified_execution _ LanguageReference.initialEntry) hd n hn

end LCMClosure
