import AslClosure.WalkFinish

namespace AslClosure.Ports.Stage
abbrev UpdateFields := Option Bool × Option Bool

/-- The flat stage-one port selects initialized clear AF/AP requests. The
historical local-record initializer can also leave both fields absent. -/
def flatUpdate : UpdateFields := (some false,some false)

end AslClosure.Ports.Stage

namespace AslClosure.Ports.Tables.Post
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

def upper (a : Address) (m : Memory.Access) := Loop.nextTable (Loop.afterFetch (Loop.initial Entry.startState) a m (last ||| 3))
def leaf (a : Address) (m : Memory.Access) (w : BitVec 64) := Loop.atLeaf (Loop.afterFetch (upper a m) a m w)

def expected (a : Address) (m : Memory.Access) (w : BitVec 64) (initial : Stage.WalkFlags.Fields) : Record :=
  let raw := (w.extractLsb' 6 2) ++ (1#1)
  ⟨(output w a 12).setWidth 64,⟨permissionBits (raw.getLsbD 2 || (0#2).getLsbD 1)
    (raw.getLsbD 1 && !(0#2).getLsbD 0) true,w.getLsbD 54 || false,w.getLsbD 53 || false⟩,
    Cache.expected false,true,w.getLsbD 50,w.getLsbD 11,w.getLsbD 52,false,3,2^12,0,
    Loop.addressFor a (upper a m),initial,.clear⟩

private theorem slotZero (mode : Memory.Access) :
    Cache.decodeFor Cache.pe Cache.mairBanks mode =
      fun index sh => if index == 0 && sh == 0 then some (Cache.expected false)
        else Cache.decodeFor Cache.pe Cache.mairBanks mode index sh := by
  funext index sh
  split
  · rename_i hit
    simp only [Bool.and_eq_true,beq_iff_eq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact Cache.realized _ _
  · rfl

theorem tagged_leaf (a : Address) (mode : Memory.Access) (write : Bool) (w : BitVec 64)
    (known : w = codeLeaf ∨ w = lowLeaf ∨ w = highLeaf) (initial : Stage.WalkFlags.Fields) :
    withLocals Entry.startState (leaf a mode w) a mode write initial =
      some ⟨.inr (expected a mode w initial),initial,some (w.getLsbD 50),some false⟩ := by
  rw [withLocals,parsed]
  simp only [Option.bind_eq_bind,Option.bind_some]
  unfold calls
  change taggedResult code Entry.startState (leaf a mode w) a
    ⟨outOfRange 48,fun n => af n mode write false false,Read.nvEffect,Entry.Regime.secure,cnp,unknownDomain,
     Cache.decodeFor Cache.pe Cache.mairBanks mode,noFault ⟨.clear,0,.read,false,false,false⟩⟩ initial = _
  rw [output_48,Read.no_effect,Entry.Regime.secure_value,no_cnp,domain_zero,slotZero mode,no_fault_status]
  rw [taggedResult,local_cnp_zero,local_gp_zero]
  rcases known with rfl | rfl | rfl <;> rfl

theorem record_result (a : Address) (mode : Memory.Access) (write : Bool) (w : BitVec 64)
    (known : w = codeLeaf ∨ w = lowLeaf ∨ w = highLeaf) (initial : Stage.WalkFlags.Fields) :
    finish Entry.startState (leaf a mode w) a mode write initial = some (.inr (expected a mode w initial)) := by
  rw [finish_project,tagged_leaf a mode write w known initial]
  rfl

theorem retained_cnp (a : Address) (mode : Memory.Access) (write : Bool) (w : BitVec 64)
    (known : w = codeLeaf ∨ w = lowLeaf ∨ w = highLeaf) (initial : Stage.WalkFlags.Fields) :
    (finish Entry.startState (leaf a mode w) a mode write initial).bind
      (fun result => match result with | .inl _ => none | .inr r => some (r.cnp,r.flags)) =
      some (false,initial) := by
  rw [record_result a mode write w known initial]
  rfl

end AslClosure.Ports.Tables.Post
