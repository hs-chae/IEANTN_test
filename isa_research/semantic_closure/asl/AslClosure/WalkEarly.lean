import AslClosure.WalkFront
import AslClosure.TableWalk

namespace AslClosure.Ports.Tables.Post
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 65000
set_option maxHeartbeats 18000000

theorem upper_fault (va : Address) (mode : Memory.Access) (write : Bool) :
    early Entry.startState (upperState va mode) va mode write = some ⟨.af,3,mode,write,false,false⟩ := by
  rw [early,parsed]
  change earlyEval code Entry.startState (upperState va mode) va (outOfRange 48) _ = _
  rw [output_48]
  have call : (fun n => af n mode write false false) = fun n => some ⟨.af,n,mode,write,false,false⟩ :=
    funext (fun n => af_result n mode write false false)
  rw [call]
  rfl

noncomputable def historicalFault (m : Memory) (a : Address) (mode : Memory.Access) (write : Bool) : Option Fault := do
  let start ← Entry.startFor mode a
  let (upper,none) ← Loop.oneOrTwo .historical (Loop.step start (Loop.hardware m mode start) a) (Loop.initial start) | none
  early start upper a mode write

theorem historical_access_flag (m : Memory) (k : Page) (a : Address) (page : a.toNat / 4096 = k.number)
    (mode : Memory.Access) (write : Bool) :
    historicalFault m a mode write = some ⟨.af,3,mode,write,false,false⟩ := by
  have bound : a.toNat < 2^25 := by
    have hi : k.number ≤ 1057 := by cases k <;> decide
    omega
  have single := (policies m k a page mode).2.1
  simp only [historicalFault,Entry.start_selected mode a Entry.noExtensions bound,Option.bind_eq_bind,Option.bind_some,
    single,upper_fault]

/-- The same post-loop evaluator used by the corrected machine returns the fault
when the original interpreter stops after the upper descriptor. -/
theorem tagged_upper (a : Address) (m : Memory.Access) (wr : Bool) (init : Stage.WalkFlags.Fields) :
    withLocals Entry.startState (upperState a m) a m wr init =
      some ⟨.inl ⟨.af,3,m,wr,false,false⟩,init,some false,some false⟩ := by
  rw [withLocals,parsed]
  simp only [Option.bind_eq_bind,Option.bind_some]
  unfold calls
  change taggedResult code Entry.startState (upperState a m) a
    ⟨outOfRange 48,fun n => af n m wr false false,_,_,_,_,_,_⟩ init = _
  rw [output_48]
  have call : (fun n => af n m wr false false) = fun n => some ⟨.af,n,m,wr,false,false⟩ :=
    funext (fun n => af_result n m wr false false)
  rw [call,taggedResult,local_cnp_zero,local_gp_zero]
  rfl

theorem returned_upper (a : Address) (m : Memory.Access) (wr : Bool) (init : Stage.WalkFlags.Fields) :
    finish Entry.startState (upperState a m) a m wr init = some (.inl ⟨.af,3,m,wr,false,false⟩) := by
  rw [finish_project,tagged_upper a m wr init]
  rfl

noncomputable def historicalResult (m : Memory) (a : Address) (mode : Memory.Access) (wr : Bool) : Option (Sum Fault Record) := do
  let out ← Envelope.execute .historical m a mode wr Stage.WalkFlags.historical
  return out.result

theorem historical_record_fault (m : Memory) (k : Page) (a : Address) (page : a.toNat / 4096 = k.number)
    (mode : Memory.Access) (wr : Bool) :
    historicalResult m a mode wr = some (.inl ⟨.af,3,mode,wr,false,false⟩) := by
  have bound : a.toNat < 2^25 := by
    have hi : k.number ≤ 1057 := by cases k <;> decide
    omega
  have single := (policies m k a page mode).2.1
  have whole := Envelope.executed .historical m a mode wr ⟨none,none⟩ Entry.startState
    (upperState a mode) none (.inl ⟨.af,3,mode,wr,false,false⟩) (Entry.start_selected mode a Entry.noExtensions bound)
    single (returned_upper a mode wr _)
  simp only [historicalResult,Stage.WalkFlags.local_unset,whole,Option.bind_eq_bind,Option.bind_some,pure]

end AslClosure.Ports.Tables.Post
