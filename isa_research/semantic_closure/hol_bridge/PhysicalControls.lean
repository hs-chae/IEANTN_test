import PhysicalTransfer

namespace HOLBridge.Physical
open HOLBridge.DeepMind HOLBridge.StatePorts HOLBridge.Ports
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000

inductive Mutation where | swapSub | dropAlignment

/-- Replace the subtraction expression by its argument reversal, or reduce the
    original PC modulus to zero. All replacements retain the exact source type. -/
def replacement (m : Mutation) (o : Op t) : Expr Γ t :=
  match m,o with
  | .swapSub,.isub => .lam Z (.lam Z (.app (.app (.atom .isub) (.var .head)) (.var (.tail .head))))
  | .dropAlignment,.mod => .lam N (.lam N (.atom (.nat 0)))
  | _,o => .atom o

def mutant (m : Mutation) : Expr Γ t → Expr Γ t
  | .atom o => replacement m o
  | .var v => .var v
  | .app f x => .app (mutant m f) (mutant m x)
  | .lam a b => .lam a (mutant m b)

private def image (pc q : BitVec 64) : BitVec 8 :=
  if q=pc then 0xad else if q=pc+1 then 0xad else if q=pc+2 then 0x0c else if q=pc+3 then 0x9b else 0

private def input (pc : BitVec 64) : State :=
  ⟨⟨pc,fun r => if r=11 then 20 else if r=13 then 3 else if r=12 then 4 else 0, fun _ => 0,0,image pc⟩,[]⟩

private def post (s : State) (v : BitVec 64) : State :=
  ⟨⟨s.arch.pc+4,fun i => if i=13 then v else s.arch.regs i,s.arch.vectors,s.arch.flags,s.arch.bytes⟩,s.history⟩

private def difference (s : State) := (s.arch.regs 11).toInt - (s.arch.regs 13).toInt*(s.arch.regs 12).toInt
private def reversed (s : State) := (s.arch.regs 13).toInt*(s.arch.regs 12).toInt - (s.arch.regs 11).toInt

private def core (s t : State) (e : Int) :=
  ∃ p v, addGraph s.arch.pc 4 p ∧ Multiply.integerGraph e v ∧
    frameGraph State t.arch.pc p t
      ⟨⟨p,fun i => if i=13 then v else s.arch.regs i,s.arch.vectors,s.arch.flags,s.arch.bytes⟩,s.history⟩

private theorem core_iff (s t : State) (e : Int) : core s t e ↔ t=post s (BitVec.ofInt 64 e) := by
  constructor
  · rintro ⟨p,v,sum,integer,frame⟩
    obtain rfl := (addGraph_iff ..).mp sum
    obtain rfl := (Multiply.integerGraph_iff ..).mp integer
    exact ((frameGraph_iff ..).mp frame).2
  · rintro rfl
    exact ⟨_,_,(addGraph_iff ..).mpr rfl,(Multiply.integerGraph_iff ..).mpr rfl,
      (frameGraph_iff ..).mpr ⟨rfl,rfl⟩⟩

private theorem exact_outcome (s t : State) :
    sourceStep .sub s t ↔ s.arch.pc.toNat%4=0 ∧ core s t (difference s) := by rfl

private theorem swap_outcome (s t : State) :
    interpret (mutant .swapSub msubOutcome) (fun _ _ => False) s t ↔
      s.arch.pc.toNat%4=0 ∧ core s t (reversed s) := by rfl

private theorem drop_outcome (s t : State) :
    interpret (mutant .dropAlignment msubOutcome) (fun _ _ => False) s t ↔ core s t (difference s) := by
  change (0:Nat)=0 ∧ core s t (difference s) ↔ _
  exact and_iff_right rfl

/-- A physical instruction image with old X11=20, X13=3 and X12=4 distinguishes
    X11-X13*X12 (8) from X13*X12-X11 (-8). -/
theorem swapped_operands_fail :
    ∃ s t : State, interpret msubGuard (fun _ _ => False) s t ∧ sourceStep .sub s t ∧
      ¬ interpret (mutant .swapSub msubOutcome) (fun _ _ => False) s t := by
  let s := input 0x400058
  let t := post s 8
  have image : HOLBridge.FamilyMemory.bytesAt s.arch (Multiply.PrimeCover.physical .sub) := by
    unfold HOLBridge.FamilyMemory.bytesAt
    decide +kernel
  refine ⟨s,t,(bytes_iff .sub _ _ _).mpr image,?_,?_⟩
  · exact (exact_outcome s t).mpr ⟨by change (0x400058#64).toNat%4=0; decide,(core_iff ..).mpr rfl⟩
  · intro h
    have neq : (8#64)≠BitVec.ofInt 64 (-8) := by decide
    exact neq (congrArg (fun x : State => x.arch.regs 13) ((core_iff ..).mp ((swap_outcome ..).mp h).2))

/-- At a misaligned original PC the same four bytes are present and removing
    just the alignment condition introduces a successor. -/
theorem dropped_alignment_fails :
    ∃ s t : State, interpret msubGuard (fun _ _ => False) s t ∧
      ¬sourceStep .sub s t ∧ interpret (mutant .dropAlignment msubOutcome) (fun _ _ => False) s t := by
  let s := input 1
  let t := post s 8
  have image : HOLBridge.FamilyMemory.bytesAt s.arch (Multiply.PrimeCover.physical .sub) := by
    unfold HOLBridge.FamilyMemory.bytesAt
    decide +kernel
  refine ⟨s,t,(bytes_iff .sub _ _ _).mpr image,?_,?_⟩
  · exact fun h => (by decide : (1#64).toNat%4≠0) ((exact_outcome ..).mp h).1
  · exact (drop_outcome ..).mpr ((core_iff ..).mpr rfl)

#print axioms swapped_operands_fail
#print axioms dropped_alignment_fails
end HOLBridge.Physical
