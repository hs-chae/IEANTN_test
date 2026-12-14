import PrefetchComparison

namespace HOLBridge.Physical.PrefetchRow
open Arm64 HOLBridge.StatePorts HOLBridge.Prefetch
open HOLBridge.FamilyMemory (bytesAt)

/-- PRFM PLDL1KEEP, [X0, XZR, LSL #0]. -/
def probe : BitVec 32 := 0xf8bf6800

def addressEntry (seed : Arm64.State) (dit : Bool) (target : BitVec 64) : Arm64.State :=
  let a : Arch := ⟨0,fun r => if r=0 then target else 0,fun _ => 0,0,fun q => FamilyMemory.byte probe q.toNat⟩
  realize a {seed with dit:=dit,status:=.Running} (fun _ => some (⟨false,false,true⟩,{}))

theorem address_image (seed : Arm64.State) (dit : Bool) (target : BitVec 64) :
    bytesAt (dm (addressEntry seed dit target)) probe := ⟨rfl,rfl,rfl,rfl⟩

/-- The entire address range has zero readable bytes. The original prefetch still
    emits each possible address for either DIT setting at the same fixed PC. -/
theorem all_addresses (p : Program) (seed : Arm64.State) (dit : Bool) (target : BitVec 64) :
    let s := addressEntry seed dit target
    (∀ a, s.mem.canRead a 1=false) ∧
    (∀ t, Step p s t ↔ t=s.advancePC) ∧
    stepEffects p s s.advancePC=[.pc 0,.memRead target 0] ∧
    StepsTrace p s s.advancePC [.pc 0,.memRead target 0] ∧
    (∀ (R : State → State → Prop), interpret (original true) R → ∀ h t, ¬R ⟨dm s,h⟩ t) := by
  let s := addressEntry seed dit target
  have raw : selected true probe := by decide
  have img := address_image seed dit target
  have ok : enabled true probe s := ⟨rfl,rfl,rfl⟩
  have step (t : Arm64.State) : Step p s t ↔ t=s.advancePC := by
    have src := fullStep p s t probe true raw img
    rw [ite_eq_left ok,and_iff_right (show s.status=.Running from rfl)] at src
    exact src
  have address : (evalAddrMode s (mode true probe)).1=target := by
    change target + (0#64 <<< 0) = target
    simp
  have trace := fullTrace p s s.advancePC probe true raw img
  rw [ite_eq_left ok,address] at trace
  refine ⟨fun _ => rfl,step,trace,?_,?_⟩
  · have path := StepsTrace.step ((step _).mpr rfl) (StepsTrace.refl s.advancePC)
    change StepsTrace p s s.advancePC [.pc 0,.memRead target 0]
    rw [trace,List.append_nil,show s.pc=0 from rfl] at path
    exact path
  · exact fun R src h t => (exact_original true R).mp src probe ⟨dm s,h⟩ t ⟨raw,img⟩

theorem addresses_distinct (a b : BitVec 64) :
    [Effect.pc 0,.memRead a 0]=[.pc 0,.memRead b 0] ↔ a=b := by simp

#print axioms all_addresses
#print axioms addresses_distinct
end HOLBridge.Physical.PrefetchRow
