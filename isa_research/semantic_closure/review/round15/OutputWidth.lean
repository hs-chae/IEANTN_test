import OriginalClosure.DupMachine

namespace RoundFifteen
open OriginalClosure

/-- An uninhabited register-word index makes the public generic write observer
    insensitive to every GPR value. The concrete FFT machine uses two words. -/
theorem empty_register_observer (imm d n : BitVec 5) (mode : imm.toNat=8 ∨ imm.toNat=24)
    (x y : Nat → UInt64) (z : Nat → Fin 0 → UInt64) (seed : BitVec 128) (status : Nat) :
    Dup.execute (Scalar.profile false) (Dup.pack true imm d n) x z seed status =
    Dup.execute (Scalar.profile false) (Dup.pack true imm d n) y z seed status := by
  rw [Dup.double_result _ _ _ _ mode,Dup.double_result _ _ _ _ mode]
  simp only [Scalar.profile,Scalar.el0_open]
  apply congrArg some
  apply congrArg (fun v : Fin 0 → UInt64 => Dup.Outcome.write d.toFin v status)
  exact Subsingleton.elim _ _

#print axioms empty_register_observer
end RoundFifteen
