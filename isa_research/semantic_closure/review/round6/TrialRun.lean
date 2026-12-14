import TrialCertificate

namespace RoundSix
open FreshA64 FreshA64.Application
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private theorem descend_trial {k : Nat} {n low p : Word}
    (h : descend k low n = some p) (large : small p=false) : trial 310 p 2=some true := by
  induction k generalizing n with
  | zero => contradiction
  | succ k ih =>
    by_cases sm : small n
    · simp [descend,sm] at h
      subst p; simp [sm] at large
    · cases t : trial 310 n 2 with
      | none => simp [descend,sm,t] at h
      | some flag => cases flag with
        | true => simp [descend,sm,t] at h; subst n; exact t
        | false =>
          by_cases down : above (n-1) low
          · exact ih (by simpa [descend,sm,t,down] using h)
          · simp [descend,sm,t,down] at h

private theorem row_trial {j low ps} (r : Rows j low ps) {p : Nat} (mem : p ∈ ps)
    (large : small p.toUInt64=false) : trial 310 p.toUInt64 2=some true := by
  induction r with
  | last _ a _ =>
    simp only [List.mem_singleton] at mem
    subst p
    exact descend_trial a.2.2.2 large
  | more _ a _ _ _ ih =>
    rcases List.mem_cons.mp mem with eq | later
    · subst p; exact descend_trial a.2.2.2 large
    · exact ih later

theorem checked_trial (i : Fin expected.length) :
    trial 310 expected[i.val].toUInt64 2=some true ∧
    expected[i.val].toUInt64.toNat = expected[i.val] ∧ 2 ≤ expected[i.val] := by
  have bounds : ∀ j : Fin expected.length,
      small expected[j.val].toUInt64=false ∧
      expected[j.val].toUInt64.toNat=expected[j.val] ∧ 2≤expected[j.val] := by decide +kernel
  exact ⟨row_trial checked_rows (List.getElem_mem _) (bounds i).1,(bounds i).2⟩

/-- An accepted trial actually visits every necessary denominator and computes a nonzero remainder. -/
theorem trial_site (o : State) (r : Regs) (m : ByteMem) (c : CodeLoaded m)
    (k : Nat) (n d scratch : Word) (f : Flags) (ok : trial k n d=some true)
    (j : Nat) (start : 0<d.toNat) (lo : d.toNat≤j) (hi : j*j≤n.toNat) :
    ∃ u, Path (view o 0x400054 (setTrial r n d scratch) f m) u ∧
      u.pc=0x400054 ∧ u.regs 11=n ∧ (u.regs 12).toNat=j ∧ n.toNat%j≠0 := by
  induction k generalizing d scratch f with
  | zero => contradiction
  | succ k induction =>
    have rejects := tested_nonfactor ok start lo hi
    by_cases same : d.toNat=j
    · exact ⟨_,.refl _,rfl,rfl,same,rejects⟩
    · have hsq : (d.toNat+1)*(d.toNat+1)≤n.toNat :=
        (Nat.mul_self_le_mul_self (by omega : d.toNat+1≤j)).trans hi
      have continues := again_of_square n d hsq
      have nz : (remainder n d == 0)=false := by
        cases h : (remainder n d == 0) <;> simp_all [trial]
      have next : trial k n (d+1)=some true := by simpa [trial,nz,continues] using ok
      have small := n.toNat_lt
      have add : (d+1).toNat=d.toNat+1 := by
        rw [UInt64.toNat_add]; apply Nat.mod_eq_of_lt; change d.toNat+1<2^64
        nlinarith
      have one : Path (view o 0x400054 (setTrial r n d scratch) f m)
          (view o (if remainder n d == 0 then 0x400074 else 0x400060)
            (setTrial r n d (remainder n d)) f m) :=
        (ins21 _ _ _ _ c).trans ((ins22 _ _ _ _ c).trans (ins23 _ _ _ _ c))
      have two : Path (view o 0x400060 (setTrial r n d (remainder n d)) f m)
          (view o (if again n d then 0x400054 else 0x400070)
            (setTrial r n (d+1) (quotient n (d+1))) (subFlags (d+1) (quotient n (d+1))) m) :=
        (ins24 _ _ _ _ c).trans ((ins25 _ _ _ _ c).trans ((ins26 _ _ _ _ c).trans (ins27 _ _ _ _ c)))
      simp only [nz,Bool.false_eq_true,ite_false] at one
      simp only [continues,ite_true] at two
      obtain ⟨u,tail,found⟩ := induction _ _ _ next (by omega) (by omega)
      exact ⟨u,one.trans (two.trans tail),found⟩

end RoundSix
