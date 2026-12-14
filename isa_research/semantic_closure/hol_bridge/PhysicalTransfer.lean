import PhysicalTerms

namespace HOLBridge.Physical
open Arm64 HOLBridge.StatePorts
open HOLBridge.Multiply.PrimeCover (Site kind rn rm rd ra physical address)
open HOLBridge.FamilyMemory (bytesAt)
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000

def original : Site → Expr [] P | .high => umulh | .add => madd | .sub => msub
def guard : Site → Expr [] (St ⇒ₚ St ⇒ₚ P) | .high => umulhGuard | .add => maddGuard | .sub => msubGuard
def outcome : Site → Expr [] (St ⇒ₚ St ⇒ₚ P) | .high => umulhOutcome | .add => maddOutcome | .sub => msubOutcome

/-- The graph is read from the right-hand side of the actual imported HOL conclusion. -/
def sourceStep (site : Site) (s t : State) : Prop :=
  interpret (outcome site) (fun _ _ => False) s t

theorem bytes_iff (site : Site) (R : State → State → Prop) (s t : State) :
    interpret (guard site) R s t ↔ bytesAt s.arch (physical site) := by
  cases site <;> dsimp only [guard,umulhGuard,maddGuard,msubGuard,interpret,Expr.eval,Op.denote,Env.cons,
    bytesAt,physical,FamilyMemory.byte]
  all_goals rfl

theorem outcome_iff (site : Site) (R : State → State → Prop) (s t : State) :
    interpret (outcome site) R s t ↔
    Multiply.nativeStep (kind site) (rn site) (rm site) (rd site) (ra site) s t := by
  cases site <;> rfl

theorem original_iff (site : Site) (R : State → State → Prop) : interpret (original site) R ↔
    ∀ s t, bytesAt s.arch (physical site) → (R s t ↔ sourceStep site s t) := by
  have exactShape : interpret (original site) R ↔
      ∀ s t, interpret (guard site) R s t → (R s t ↔ interpret (outcome site) R s t) := by
    cases site
    · exact umulh_structure R
    · exact madd_structure R
    · exact msub_structure R
  refine exactShape.trans ?_
  constructor
  · intro h s t image
    exact (h s t ((bytes_iff ..).mpr image)).trans ((outcome_iff ..).trans (outcome_iff ..).symm)
  · intro h s t image
    exact (h s t ((bytes_iff ..).mp image)).trans ((outcome_iff ..).trans (outcome_iff ..).symm)

theorem deterministic (site : Site) (s : CpuState O Meta) (h : History) (t : State) :
    sourceStep site ⟨dm s,h⟩ t ↔ s.pc.toNat%4=0 ∧
    t=⟨dm (Multiply.doneState s (kind site) (rn site) (rm site) (rd site) (ra site)),h⟩ := by
  unfold sourceStep
  rw [outcome_iff,Multiply.nativeStep,Multiply.graph_iff]
  rfl

def Comparison [VmMeta Meta] (site : Site) (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) : Prop :=
  (∀ t, sourceStep site s t → ∃ u, Step p y u ∧ Related t u) ∧
  (∀ u, Step p y u → ∃ t, sourceStep site s t ∧ Related t u)

theorem comparison_iff [VmMeta Meta] (site : Site) (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (matchState : Related s y) (bytes : bytesAt s.arch (physical site)) :
    Comparison site p s y ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true else y.status≠.Running := by
  unfold Comparison sourceStep
  simp only [outcome_iff]
  apply Multiply.all_outcomes_iff p s y _ _ _ _ _ matchState
  exact (Multiply.PrimeCover.field_words site) ▸ bytes

/-- The comparison is valid for the relation on the left of the imported
    original theorem, on precisely those source states meeting its byte guard. -/
theorem original_comparison_iff [VmMeta Meta] (site : Site) (R : State → State → Prop)
    (originalProof : interpret (original site) R) (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (matchState : Related s y) (bytes : bytesAt s.arch (physical site)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true else y.status≠.Running := by
  have port (t : State) := (original_iff site R).mp originalProof s t bytes
  simp only [port]
  exact comparison_iff site p s y matchState bytes

theorem observations (site : Site) (p : Program) (s u : Arm64.State) (h : History) (t : State)
    (bytes : bytesAt (dm s) (physical site)) (native : sourceStep site ⟨dm s,h⟩ t) :
    t.history=h ∧ stepEffects p s u=.pc s.pc :: (if s.mem.canExec s.pc 4=true ∧ s.dit=false then
        [.nonDit (Multiply.leak s (kind site) (rn site) (rm site) (ra site))] else []) := by
  exact Multiply.events p s u h t _ _ _ _ _ ((Multiply.PrimeCover.field_words site) ▸ bytes) ((outcome_iff ..).mp native)

theorem all_coordinates (s : State) (seed : CpuState O Meta) (attrs : BitVec 64 → Option (Perm × Meta)) :
    ∃ y : CpuState O Meta, Related s y ∧ (∀ q, y.mem.perm q=(attrs q).map Prod.fst) ∧ y.status=seed.status := by
  exact ⟨realize s.arch seed attrs,(dm_onto ..).1.symm,(dm_onto ..).2⟩

#print axioms original_iff
#print axioms comparison_iff
#print axioms original_comparison_iff
#print axioms observations
#print axioms all_coordinates
end HOLBridge.Physical
