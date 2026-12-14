import OriginalClosure.RawAddWorkloads

namespace OriginalClosure.StrictFlagHistory
open FreshFP SemanticFP
open FreshFP.Strict
set_option maxRecDepth 131072
set_option maxHeartbeats 6000000

/-- The previously admitted strict transition updates FPSR only by OR-ing in IXC. -/
theorem status_update {im code s t} (ok : Strict.tick im code s=some t) :
    t.fpsr=s.fpsr ∨ t.fpsr=s.fpsr ||| 16 := by
  by_cases aligned : s.pc.toNat%4=0
  · cases found : code[(s.pc-im.textBase).toNat/4]?.join with
    | none => simp [Strict.tick,aligned,found] at ok
    | some inst =>
      cases inst <;> simp [Strict.tick,aligned,found,Option.bind_eq_some_iff] at ok
      all_goals grind
  · simp [Strict.tick,aligned] at ok

theorem after_set {im code s u n} (start : s.fpsr=16) (ok : Strict.trace im code n s=some u) : u.fpsr=16 := by
  induction n generalizing s with
  | zero => cases ok; exact start
  | succ k ih =>
    cases step : Strict.tick im code s with
    | none => simp [Strict.trace,step] at ok
    | some t =>
      apply ih (s:=t) _ (by simpa [Strict.trace,step] using ok)
      rcases status_update step with h|h <;> simp [h,start]


private theorem append_trace (im code) (n m : Nat) (s : State) :
    Strict.trace im code (n+m) s=(Strict.trace im code n s).bind (Strict.trace im code m) := by
  induction n generalizing s with
  | zero => simp [Strict.trace]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [Strict.trace]
    cases h : Strict.tick im code s <;> simp [ih]

private theorem source_extension {s t : State} (b : Bool)
    (done : Strict.tick strictNu (Strict.table strictNu) s=some t) :
    RawAddWorkloads.scalar b s=some t := by
  obtain ⟨valid,reference⟩ := Nu.step_correct _ _ _ _ done
  apply RawAddWorkloads.scalar_keep
  apply NormalAddMachine.preserves
  rw [ImmediateFloat.extended]
  apply TinyWorkload.keep_nu
  rwa [Scalar.Raw.nu_eq,FPControl.Raw.same,FPControl.valid_step _ _ valid]

theorem transport {s t : State} {k i : Nat} (choices : Nat → State → Bool)
    (ok : Strict.trace strictNu (Strict.table strictNu) k s=some t) :
    Scalar.follow RawAddWorkloads.scalar choices i k s=some t := by
  induction k generalizing i s with
  | zero => exact ok
  | succ k ih =>
    cases h : Strict.tick strictNu (Strict.table strictNu) s with
    | none => simp [Strict.trace,h] at ok
    | some mid =>
      simpa [Scalar.follow,source_extension _ h] using (ih (by simpa [Strict.trace,h] using ok))

private theorem first_ten : ∀ i : Fin 11,
    (Strict.trace strictNu decodedNu i.val Strict.nuStart).map State.fpsr=some (if i.val<10 then 0 else 16) := by
  decide +kernel

/-- The tenth instruction is the first to raise IXC. For every schedule, its
    flag value persists through the complete first return of the ν program. -/
theorem waveform (choices : Nat → State → Bool) (i k : Nat) (live : k≤12245) :
    ∃ t, Scalar.follow RawAddWorkloads.scalar choices i k Strict.nuStart=some t ∧
      t.fpsr=if k<10 then 0 else 16 := by
  have full := Strict.completeTrace
  rw [show 12245=k+(12245-k) by omega,append_trace] at full
  cases pref : Strict.trace strictNu (Strict.table strictNu) k Strict.nuStart with
  | none => simp [pref] at full
  | some t =>
    refine ⟨t,transport choices pref,?_⟩
    rw [Strict.checkedDecode] at pref
    by_cases early : k<10
    · have seen := first_ten ⟨k,by omega⟩
      simpa [pref,early] using seen
    · simp only [early,ite_false]
      have cut : 10≤k := by omega
      rw [show k=10+(k-10) by omega,append_trace] at pref
      cases h : Strict.trace strictNu decodedNu 10 Strict.nuStart with
      | none => simp [h] at pref
      | some u =>
        have event := first_ten ⟨10,by decide⟩
        change (Strict.trace strictNu decodedNu 10 Strict.nuStart).map State.fpsr=some 16 at event
        exact after_set (by simpa [h] using event) (by simpa [h] using pref)

private def beforeFirstAdd : State := (Strict.trace strictNu decodedNu 9 Strict.nuStart).getD Strict.nuStart
private def afterFirstAdd : State := (Strict.trace strictNu decodedNu 10 Strict.nuStart).getD Strict.nuStart

/-- At the first exception the original operands determine even the signed
    difference between the returned D0 and the exact rational sum. -/
theorem first_roundoff (choices : Nat → State → Bool) (i : Nat) :
    ∃ s t, Scalar.follow RawAddWorkloads.scalar choices i 9 Strict.nuStart=some s ∧
      s.pc=0x400024 ∧ s.v[2]! = 0x3ff0000000000000 ∧ s.v[0]! = 0x3e54c388b37f2528 ∧ s.fpsr=0 ∧
      Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)=some 0x1e602840 ∧
      RawAddWorkloads.scalar (choices (i+9) s) s=some t ∧
      t.v[0]! = 0x3ff000000530e22d ∧ t.fpsr=16 ∧
      (do let a ← Arm.unpack64 s.v[2]!; let b ← Arm.unpack64 s.v[0]!; let z ← Arm.unpack64 t.v[0]!
          return z.real-(a.real+b.real))=some (1055579/(2:ℚ)^75) := by
  have prior : Strict.trace strictNu decodedNu 9 Strict.nuStart=some beforeFirstAdd := by decide +kernel
  have act : Strict.tick strictNu decodedNu beforeFirstAdd=some afterFirstAdd := by decide +kernel
  rw [←Strict.checkedDecode] at prior act
  refine ⟨beforeFirstAdd,afterFirstAdd,transport choices prior,?_,?_,?_,?_,?_,source_extension _ act,?_,?_,?_⟩ <;>
    decide +kernel

end OriginalClosure.StrictFlagHistory
