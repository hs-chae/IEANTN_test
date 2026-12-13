import ASL.Transport

namespace BinaryLCM.LanguageReference
open BinaryLCM.Reference

/-- Any path that follows the reference step while the PC is inside the call
reaches the same result before the finite bound. Nothing is required of the
path after it has reached the return address. -/
theorem path_hits_return (next : Tick) (path : Nat → State)
    (follow : ∀ k, (path k).pc ≠ 0x410020#64 → next (path k) = some (path (k+1)))
    (fuel start : Nat) (out : State)
    (done : runCall next fuel (some (path start)) = some out) :
    ∃ k, start ≤ k ∧ k ≤ start+fuel ∧ path k = out ∧ out.pc = 0x410020#64 := by
  induction fuel generalizing start with
  | zero =>
    by_cases h : (path start).pc = 0x410020#64
    · obtain rfl : path start = out := by simpa [runCall,h] using done
      exact ⟨start,by omega,by omega,rfl,h⟩
    · simp [runCall,h] at done
  | succ n ih =>
    by_cases h : (path start).pc = 0x410020#64
    · obtain rfl : path start = out := by simpa [runCall,h] using done
      exact ⟨start,by omega,by omega,rfl,h⟩
    · have rest : runCall next n (some (path (start+1))) = some out := by
        simpa [runCall,h,follow start h] using done
      obtain ⟨k,l,u,e,pc⟩ := ih (start+1) rest
      exact ⟨k,by omega,by omega,e,pc⟩

end BinaryLCM.LanguageReference
