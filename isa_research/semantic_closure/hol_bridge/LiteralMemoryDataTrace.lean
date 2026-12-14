import LiteralMemoryComparison
import RegMemoryDataTrace

namespace HOLBridge.Physical.LiteralRow
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.LiteralMemory
open HOLBridge.FamilyMemory (bytesAt)
open HOLBridge.RegisterOffset (packed)

def loadDiscard : BitVec 32 := word false 1 2 31

def entry (seed : Arm64.State) (dit : Bool) (value : BitVec 64) : Arm64.State :=
  let a : Arch := ⟨0,fun _ => 0,fun _ => 0,0,fun q =>
    if q.toNat<4 then FamilyMemory.byte loadDiscard q.toNat else value.extractLsb' (8*(q.toNat-8)) 8⟩
  realize a {seed with dit:=dit,status:=.Running} (fun _ => some (Perm.rx,{}))

theorem literal_word : loadDiscard=0x5800005f#32 := by decide

theorem discards (p : Program) (seed : Arm64.State) (dit : Bool) (value : BitVec 64) :
    let s := entry seed dit value
    (∀ u, Step p s u ↔ u=s.advancePC) ∧
    stepEffects p s s.advancePC=[.pc 0,.memRead 8 8,.nonDit [value]] ∧
    StepsTrace p s s.advancePC [.pc 0,.memRead 8 8,.nonDit [value]] ∧
    (∀ (R : State → State → Prop), interpret literalMem R → ∀ h t, ¬R ⟨dm s,h⟩ t) := by
  let s := entry seed dit value
  have img : bytesAt (dm s) loadDiscard := ⟨rfl,rfl,rfl,rfl⟩
  have step (u : Arm64.State) : Step p s u ↔ u=s.advancePC := by
    have h := fullStep p s u false 1 2 31 img
    rw [and_iff_right (show s.status=.Running from rfl),
      ite_eq_left (show s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true from ⟨rfl,rfl⟩)] at h
    exact h
  have bits : packed true s.mem 8=value := RegMemory.DataTrace.word_value seed dit value
  have words : packBytesLE (s.mem.readBytes 8 8)=[value] :=
    (SiteMemory.packed_eight ..).trans (congrArg (fun x => [x]) bits)
  have trace := fullTrace p s s.advancePC false 1 2 31 img
  have permission : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true := ⟨rfl,rfl⟩
  rw [ite_eq_left permission] at trace
  change stepEffects p s s.advancePC=.pc 0 :: (if s.mem.canRead 8 8 then
    dataRead s 8 8 else []) at trace
  rw [ite_eq_left (show s.mem.canRead 8 8=true from rfl)] at trace
  simp only [dataRead,words] at trace
  refine ⟨step,trace,?_,?_⟩
  · simpa only [trace,List.append_nil] using StepsTrace.step ((step _).mpr rfl) (StepsTrace.refl s.advancePC)
  · exact fun R root h t => (exact_original R).mp root loadDiscard ⟨dm s,h⟩ t ⟨fixed ..,img⟩

/-- Two discarded 64-bit loads at PC 0 read the same bytes from address 8.
    In the original Linux trace, DIT hides the register-offset value but
    retains the literal value. -/
theorem dit_addressing (p : Program) (seed : Arm64.State) (value : BitVec 64) :
    let reg := RegMemory.DataTrace.entry seed true value
    let lit := entry seed true value
    stepEffects p reg (RegMemory.DataTrace.loadDiscard.next reg)=[.pc 0,.memRead 8 8] ∧
    stepEffects p lit lit.advancePC=[.pc 0,.memRead 8 8,.nonDit [value]] :=
  ⟨(RegMemory.DataTrace.discarded_load p seed true value []).2.2.1,(discards p seed true value).2.1⟩

#print axioms discards
#print axioms dit_addressing
end HOLBridge.Physical.LiteralRow
