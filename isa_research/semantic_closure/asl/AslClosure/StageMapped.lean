import AslClosure.WalkCallerCore

namespace AslClosure.Ports.Stage.Mapped
open BinaryLCM BinaryLCM.Reference BinaryLCM.ASL.Platform Tables
set_option maxRecDepth 65000

def padding (a : Address) : Tail.Record Permission.Bits Unit := ⟨⟨a,true,false⟩,⟨0,false,false⟩,0,false,()⟩

def eligible (m : Memory) (k : Page) (a : Address) (n : Nat) : Bool :=
  n != 0 && fitsPA a n && covers m k a n

/-- Run the source caller when the entire nonempty input fits the physical address space
and lies in a represented leaf with the matching protection. Other byte maps use the
existing stage service. -/
noncomputable def descriptor (m : Memory) (a : Address) (n : Nat) (mode : Memory.Access) : Descriptor :=
  match pageAt a with
  | some k =>
    if eligible m k a n then
      (Caller.run .eac1 m ⟨a,mode,mode == .write,n⟩ (some corrected) (padding a)).getD ⟨a,true,false⟩
    else Stage.descriptor m a n mode
  | none => Stage.descriptor m a n mode

theorem covered (m : Memory) (k : Page) (a : Address) (n : Nat) (mode : Memory.Access)
    (page : pageAt a = some k) (use : eligible m k a n = true) :
    some (descriptor m a n mode) = Caller.run .eac1 m ⟨a,mode,mode == .write,n⟩ (some corrected) (padding a) := by
  simp only [descriptor,page,use,ite_true,Caller.initialized_published m k a (pageAt_number page),Option.getD_some]

private theorem rights (k : Page) (mode : Memory.Access) : Caller.permitted k mode = Memory.permits mode (some k.protection) := by
  cases k <;> cases mode <;> rfl

theorem descriptor_eq : descriptor = stage1 := by
  funext m a n mode
  cases page : pageAt a with
  | none => simp only [descriptor,page,Stage.descriptor_eq]
  | some k =>
    by_cases use : eligible m k a n = true
    · have exactStage := covered m k a n mode page use
      rw [Caller.initialized_published m k a (pageAt_number page)] at exactStage
      simp only [Option.some.injEq] at exactStage
      simp only [eligible,Bool.and_eq_true,bne_iff_ne] at use
      have perms := Tables.uniform m k a n mode use.2
      rw [exactStage,stage1,use.1.2,perms,rights]
      simp [use.1.1]
    · simp [descriptor,page,use,Stage.descriptor_eq]

end AslClosure.Ports.Stage.Mapped
