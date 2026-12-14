import UniqueTrace
import Branches

namespace RoundSix.Control
open Arm64 FreshTransfer FreshA64.Application HOLBridge.DeepMind
set_option maxRecDepth 65536

def caller : Arm64.State :=
  { os := {}, pc := base.toBitVec, sp := canonicalEntry.sp.toBitVec
    regs := ⟨fun r => (canonicalEntry.regs r.toNat).toBitVec⟩
    mem := Mem.ofFn
      (fun a => if a=0x410023 then 0x14 else (FreshA64.producerMem (.ofBitVec a)).toBitVec)
      (fun a => if onlyOutput (.ofBitVec a) then some Perm.rw else some Perm.rx) }

theorem entry : Entry (project caller) :=
  ⟨rfl,by unfold CodeLoaded; decide +kernel,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem grants : Grants caller.mem := ⟨by decide +kernel,by decide +kernel⟩

private theorem until_trace {p : Program} {a f : Arm64.State}
    (walk : StepsUntil p (fun z => z.pc=stop.toBitVec) a f)
    (hit : f.pc=stop.toBitVec) : ∃ tr, First p a f tr := by
  induction walk with
  | refl s => exact ⟨[],.here _ hit⟩
  | step live edge _ ih => obtain ⟨tr,r⟩ := ih hit; exact ⟨_,.next live edge r⟩

private theorem append {p : Program} {s t f : Arm64.State} {tr tail}
    (walk : StepsTrace p s t tr) (rest : StepsTrace p t f tail) :
    StepsTrace p s f (tr++tail) := by
  induction walk with
  | refl => exact rest
  | step edge _ ih => simpa [List.append_assoc] using StepsTrace.step edge (ih rest)

/-- An admitted original caller can return to a genuine B . instruction. Taking that one step
    produces a second unrestricted trace to the same final machine state and output buffer. -/
theorem extra_return_step (p : Program) :
    ∃ f tr, OriginalOutput caller f ∧ First p caller f tr ∧
      StepsTrace p caller f (tr++[.pc stop.toBitVec]) ∧
      ¬ First p caller f (tr++[.pc stop.toBitVec]) := by
  obtain ⟨⟨f,walk,out,frame,perm⟩,_⟩ := original_machine_returns p caller entry rfl grants
  obtain ⟨tr,first⟩ := until_trace walk out.1
  have live : f.status=.Running := congrArg Prod.fst frame
  have here := out.1
  have rx : f.mem.canExec f.pc 4=true := by
    rw [here]
    exact (allPerm_congr f.mem caller.mem perm _ _ _).trans (by decide +kernel)
  have bytes := (original_frame out).2.2.2
  have word : f.mem.read32 f.pc = branchWord false 0 := by
    rw [here]
    unfold Mem.read32
    rw [bytes _ (by left;decide),bytes _ (by left;decide),bytes _ (by left;decide),bytes _ (by left;decide)]
    rfl
  have align : f.pc.toNat%4=0 := here ▸ (by decide)
  have edge : Step p f f := by
    apply (branchStep p f f false 0 live align rx word).mpr
    change f = f.setPC (f.pc+0#64)
    rw [BitVec.add_zero]; rfl
  have obs := branchTrace p f f false 0 align rx word
  have suffix := StepsTrace.step edge (.refl f)
  rw [obs,here] at suffix
  obtain ⟨_,_,_,_,unique⟩ := canonical p caller entry rfl grants
  refine ⟨f,tr,out,first,append first.trace (by simpa using suffix),?_⟩
  intro again
  have eq := (unique _ _ again).2.trans (unique _ _ first).2.symm
  have len := congrArg List.length eq
  simp at len

#print axioms extra_return_step
end RoundSix.Control
