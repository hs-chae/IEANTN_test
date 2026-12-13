import BranchSimulation
import RowSimulation

namespace HOLBridge.EventPorts
open Arm64 HOLBridge.DeepMind HOLBridge.StatePorts

abbrev AddressSize := BitVec 64 × Nat
abbrev MemPayload := Sum AddressSize AddressSize
abbrev JumpPayload := BitVec 64 × BitVec 64 × Bool
abbrev Rest := Sum (BitVec 64 × BitVec 64)
  (Sum (BitVec 64 × BitVec 64 × Nat) (Sum AddressSize (BitVec 64)))
abbrev MemOther := Sum JumpPayload Rest
abbrev JumpOther := Sum MemPayload Rest
abbrev Payload := Sum MemPayload MemOther

def fromAccess : Access → MemPayload
  | .load a n => .inl (a,n)
  | .store a n => .inr (a,n)

def toAccess : MemPayload → Access
  | .inl (a,n) => .load a n
  | .inr (a,n) => .store a n

def fromMem : Sum Access MemOther → Payload
  | .inl v => .inl (fromAccess v)
  | .inr rest => .inr rest

def toMem : Payload → Sum Access MemOther
  | .inl v => .inl (toAccess v)
  | .inr rest => .inr rest

def fromJump : Sum DirectBranch.Jump JumpOther → Payload
  | .inl ⟨a,b,taken⟩ => .inr (.inl (a,b,taken))
  | .inr (.inl mem) => .inl mem
  | .inr (.inr rest) => .inr (.inr rest)

def toJump : Payload → Sum DirectBranch.Jump JumpOther
  | .inl mem => .inr (.inl mem)
  | .inr (.inl (a,b,taken)) => .inl ⟨a,b,taken⟩
  | .inr (.inr rest) => .inr (.inr rest)

theorem mem_left (a : Sum Access MemOther) : toMem (fromMem a)=a := by
  rcases a with (⟨_,_⟩|⟨_,_⟩)|r <;> rfl
theorem mem_right (p : Payload) : fromMem (toMem p)=p := by
  rcases p with (⟨_,_⟩|⟨_,_⟩)|r <;> rfl
theorem jump_left (a : Sum DirectBranch.Jump JumpOther) : toJump (fromJump a)=a := by
  rcases a with ⟨_,_,_⟩|(r|r) <;> rfl
theorem jump_right (p : Payload) : fromJump (toJump p)=p := by
  rcases p with p|(⟨_,_,_⟩|p) <;> rfl

theorem history_isomorphisms :
    (∀ l : List (Sum Access MemOther), (l.map fromMem).map toMem=l) ∧ (∀ l : List Payload, (l.map toMem).map fromMem=l) ∧
    (∀ l : List (Sum DirectBranch.Jump JumpOther), (l.map fromJump).map toJump=l) ∧ (∀ l : List Payload, (l.map toJump).map fromJump=l) := by
  repeat' apply And.intro
  all_goals intro l; induction l <;> simp_all [mem_left,mem_right,jump_left,jump_right,Function.comp_def]

theorem memory_event [VmMeta V] (s : CpuState O V) (h : SiteMemory.History MemOther)
    (t : NativeFields (SiteMemory.History MemOther)) (wide b : Bool) (n m d : BitVec 5) (k : Bool)
    (sp : FamilyMemory.ready (dm s) n) (st : RegisterOffset.nativeStep wide b n m d k ⟨dm s,h⟩ t) :
    let a := RegisterOffset.address wide k (dm s) n m
    t.history.map fromMem = .inl (if b then .inl (a,RegisterOffset.width wide) else
      .inr (a,RegisterOffset.width wide)) :: h.map fromMem := by
  obtain rfl := (RegisterOffset.normal_iff ..).mp (st.2 sp)
  cases b <;> rfl

theorem jump_event (s : CpuState O V) (h : DirectBranch.History JumpOther)
    (t : NativeFields (DirectBranch.History JumpOther)) (link : Bool) (imm : BitVec 26)
    (st : DirectBranch.nativeStep link imm ⟨dm s,h⟩ t) :
    t.history.map fromJump = .inr (.inl (s.pc,s.pc+branchOffset imm,true))::h.map fromJump := by
  obtain rfl := (DirectBranch.graph_iff ..).mp st.2
  rfl

#print axioms history_isomorphisms
#print axioms memory_event
#print axioms jump_event
end HOLBridge.EventPorts
