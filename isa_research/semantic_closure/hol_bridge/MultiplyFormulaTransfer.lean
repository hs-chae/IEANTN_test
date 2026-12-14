import MultiplyFormulaTerms

namespace HOLBridge.Physical.MulFamily
open Arm64 HOLBridge.DeepMind HOLBridge.StatePorts HOLBridge.Ports
open HOLBridge.Multiply (Kind)
open HOLBridge.FamilyMemory (bytesAt byte zr)
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000

def original : Kind → Expr [] P
  | .acc false false => wmadd
  | .acc false true => wmsub
  | .acc true false => xmadd
  | .acc true true => xmsub
  | .high false => hu
  | .high true => hs
  | .long false => umaddl
  | .long true => umsubl

def guard (k : Kind) (R : State → State → Prop) (n m d a : BitVec 5) (s t : State) : Prop :=
  match k with
  | .acc false false => interpret wmaddGuard R n m d a s t
  | .acc false true => interpret wmsubGuard R n m d a s t
  | .acc true false => interpret xmaddGuard R n m d a s t
  | .acc true true => interpret xmsubGuard R n m d a s t
  | .high false => interpret huGuard R n m d s t
  | .high true => interpret hsGuard R n m d s t
  | .long false => interpret umaddlGuard R n m d a s t
  | .long true => interpret umsublGuard R n m d a s t

def outcome (k : Kind) (R : State → State → Prop) (n m d a : BitVec 5) (s t : State) : Prop :=
  match k with
  | .acc false false => interpret wmaddOutcome R n m d a s t
  | .acc false true => interpret wmsubOutcome R n m d a s t
  | .acc true false => interpret xmaddOutcome R n m d a s t
  | .acc true true => interpret xmsubOutcome R n m d a s t
  | .high false => interpret huOutcome R n m d s t
  | .high true => interpret hsOutcome R n m d s t
  | .long false => interpret umaddlOutcome R n m d a s t
  | .long true => interpret umsublOutcome R n m d a s t

theorem structure_iff (k : Kind) (R : State → State → Prop) : interpret (original k) R ↔
    ∀ n m d a s t, guard k R n m d a s t → (R s t ↔ outcome k R n m d a s t) := by
  cases k with
  | acc hi sub =>
    cases hi <;> cases sub
    · exact wmadd_structure R
    · exact wmsub_structure R
    · exact xmadd_structure R
    · exact xmsub_structure R
  | long sub =>
    cases sub
    · exact umaddl_structure R
    · exact umsubl_structure R
  | high sg =>
    cases sg <;> first | rw [show original (.high false)=hu by rfl,hu_structure] | rw [show original (.high true)=hs by rfl,hs_structure]
    all_goals exact ⟨fun h n m d _ s t => h n m d s t,fun h n m d s t => h n m d 31 s t⟩

def numeral (k : Kind) (n m d a : BitVec 5) : Nat :=
  let suffix:=n.toNat*32+d.toNat
  match k with
  | .acc hi sub => (if hi then (if sub then 2600501248 else 2600468480) else (if sub then 453017600 else 452984832))+
      (m.toNat*65536+(a.toNat*1024+suffix))
  | .long sub => (if sub then 2610987008 else 2610954240)+(m.toNat*65536+(a.toNat*1024+suffix))
  | .high sg => (if sg then 2604694528 else 2613083136)+(m.toNat*65536+suffix)

theorem numeral_eq (k : Kind) (n m d a : BitVec 5) : numeral k n m d a=(Multiply.word k n m d a).toNat := by
  rw [Multiply.numeric]
  cases k with
  | acc hi sub => cases hi <;> cases sub <;> simp [numeral] <;> omega
  | long sub => cases sub <;> simp [numeral] <;> omega
  | high sg => cases sg <;> simp [numeral] <;> omega

def byteGuard (a : Arch) (w : BitVec 32) : Prop :=
  let v:=w.toNat
  a.bytes a.pc=BitVec.ofNat 8 (v%256) ∧ a.bytes (a.pc+1)=BitVec.ofNat 8 ((v/256)%256) ∧
  a.bytes (a.pc+2)=BitVec.ofNat 8 ((v/65536)%256) ∧ a.bytes (a.pc+3)=BitVec.ofNat 8 ((v/16777216)%256)

theorem guard_form (k : Kind) (R : State → State → Prop) (n m d a : BitVec 5) (s t : State) :
    guard k R n m d a s t ↔ byteGuard s.arch (BitVec.ofNat 32 (numeral k n m d a)) := by
  cases k with
  | acc hi sub => cases hi <;> cases sub <;> rfl
  | long sub => cases sub <;> rfl
  | high sg => cases sg <;> rfl

private theorem lane (w : BitVec 32) (i : Nat) :
    BitVec.ofNat 8 ((w.toNat/2^(8*i))%256)=byte w i := by
  apply BitVec.eq_of_toNat_eq
  simp [byte,BitVec.extractLsb',Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]

theorem byteGuard_iff (a : Arch) (w : BitVec 32) : byteGuard a w ↔ bytesAt a w := by
  have zero : BitVec.ofNat 8 (w.toNat%256)=byte w 0 := by simpa using lane w 0
  have one : BitVec.ofNat 8 ((w.toNat/256)%256)=byte w 1 := lane w 1
  have two : BitVec.ofNat 8 ((w.toNat/65536)%256)=byte w 2 := lane w 2
  have three : BitVec.ofNat 8 ((w.toNat/16777216)%256)=byte w 3 := lane w 3
  simp only [byteGuard,bytesAt,zero,one,two,three]
  rfl

theorem guard_iff (k : Kind) (R : State → State → Prop) (n m d a : BitVec 5) (s t : State) :
    guard k R n m d a s t ↔ bytesAt s.arch (Multiply.word k n m d a) := by
  rw [guard_form,numeral_eq,BitVec.ofNat_toNat,BitVec.setWidth_eq,byteGuard_iff]

private def narrowOutcome (sub : Bool) (n m d a : BitVec 5) (s t : State) :=
  s.arch.pc.toNat%4=0 ∧ ∃ (pc : BitVec 64) (v : BitVec 32), addGraph s.arch.pc 4 pc ∧
   Multiply.integerGraph (Multiply.expression (.acc false sub) (zr s.arch n) (zr s.arch m) (zr s.arch a)) v ∧
   frameGraph State t.arch.pc pc t (Multiply.assemble s d pc (v.zeroExtend 64))

private theorem narrow_iff (sub : Bool) (n m d a : BitVec 5) (s t : State) :
    narrowOutcome sub n m d a s t ↔ Multiply.nativeStep (.acc false sub) n m d a s t := by
  apply and_congr_right
  intro _
  unfold Multiply.graph Multiply.valueGraph
  simp only [Multiply.width,Bool.false_eq_true,↓reduceIte]
  constructor
  · rintro ⟨pc,v,sum,h,fr⟩
    exact ⟨pc,_,sum,⟨v,h,rfl⟩,fr⟩
  · rintro ⟨pc,_,sum,⟨v,h,rfl⟩,fr⟩
    exact ⟨pc,v,sum,h,fr⟩

theorem outcome_iff (k : Kind) (R : State → State → Prop) (n m d a : BitVec 5) (s t : State) :
    outcome k R n m d a s t ↔ Multiply.nativeStep k n m d a s t := by
  cases k with
  | acc hi sub =>
    cases hi
    · refine Iff.trans ?_ (narrow_iff sub n m d a s t)
      cases sub <;> rfl
    · cases sub <;> rfl
  | high sg => cases sg <;> rfl
  | long sub => cases sub <;> rfl

def sourceStep (k : Kind) (n m d a : BitVec 5) := outcome k (fun _ _ => False) n m d a

theorem exact_original (k : Kind) (R : State → State → Prop) : interpret (original k) R ↔
    ∀ n m d a s t, bytesAt s.arch (Multiply.word k n m d a) → (R s t ↔ sourceStep k n m d a s t) := by
  rw [structure_iff]
  constructor
  · intro h n m d a s t img
    exact (h n m d a s t ((guard_iff ..).mpr img)).trans ((outcome_iff ..).trans (outcome_iff ..).symm)
  · intro h n m d a s t img
    exact (h n m d a s t ((guard_iff ..).mp img)).trans ((outcome_iff ..).trans (outcome_iff ..).symm)

theorem comparison_iff [VmMeta Meta] (k : Kind) (n m d a : BitVec 5) (p : CpuProgram O Meta)
    (s : State) (y : CpuState O Meta) (related : Related s y) (bytes : bytesAt s.arch (Multiply.word k n m d a)) :
    ((∀ t, sourceStep k n m d a s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, sourceStep k n m d a s t ∧ Related t u)) ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true else y.status≠.Running := by
  simp only [sourceStep,outcome_iff]
  exact Multiply.all_outcomes_iff p s y k n m d a related bytes

theorem original_comparison_iff [VmMeta Meta] (k : Kind) (R : State → State → Prop) (proof : interpret (original k) R)
    (n m d a : BitVec 5) (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (related : Related s y) (bytes : bytesAt s.arch (Multiply.word k n m d a)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
      if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true else y.status≠.Running := by
  have port (t : State) := (exact_original ..).mp proof n m d a s t bytes
  simp only [port,sourceStep,outcome_iff]
  exact Multiply.all_outcomes_iff p s y k n m d a related bytes

theorem observations (k : Kind) (R : State → State → Prop) (proof : interpret (original k) R)
    (n m d a : BitVec 5) (p : Program) (s u : Arm64.State) (h : History) (t : State)
    (bytes : bytesAt (dm s) (Multiply.word k n m d a)) (st : R ⟨dm s,h⟩ t) :
    t.history=h ∧ stepEffects p s u=.pc s.pc :: (if s.mem.canExec s.pc 4=true ∧ s.dit=false then
        [.nonDit (Multiply.leak s k n m a)] else []) := by
  have hu := ((exact_original ..).mp proof n m d a ⟨dm s,h⟩ t bytes).mp st
  exact Multiply.events p s u h t k n m d a bytes ((outcome_iff ..).mp hu)

#print axioms exact_original
#print axioms comparison_iff
#print axioms original_comparison_iff
#print axioms observations
end HOLBridge.Physical.MulFamily
