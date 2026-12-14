import Transcript
namespace RoundSeven.Control
open Arm64
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

/-- This real numeric program changes the middle word to NOP and revisits the test
    with the next divisor. The original image would reject 9 at divisor 3. -/
def raw (a : BitVec 64) : BitVec 32 :=
  if a=0x400054 then LCMClosure.UnsignedDivision.word 11 12 13 else
  if a=0x40005c then HOLBridge.TestBranch.word LCMClosure.TrialArithmetic.branch else
  if a=0x400060 then 0x9100058c else
  if a=0x400064 then 0x17fffffc else 0xd503201f

def initial : State :=
  {os := {},pc:=0x400054,dit:=true
   regs := ⟨fun r => if r=11 then 9 else if r=12 then 2 else 0⟩
   mem := Mem.ofFn (fun a => (raw (a &&& 0xfffffffffffffffc#64)).extractLsb' (8*(a.setWidth 2).toNat) 8)
     (fun _ => some Perm.rx)}

def run (p : Program) : Nat → State → Option (State × List Effect)
  | 0,s => some (s,[])
  | k+1,s => do
    if s.status≠.Running then none else
      let i ← p.fetchMem s.mem s.pc
      if i=.system false 0 then none else
        let u := execInstPure i s
        let (f,tail) ← run p k u
        return (f,stepEffects p s u++tail)

theorem real_run {p k s f tr} (h : run p k s=some (f,tr)) : StepsTrace p s f tr := by
  induction k generalizing s f tr with
  | zero => cases Option.some.inj h; exact .refl _
  | succ k ih =>
    simp only [run] at h
    split at h
    · contradiction
    · rename_i running
      obtain ⟨i,fetch,rest⟩ := Option.bind_eq_some_iff.mp h
      split at rest
      · contradiction
      · rename_i pure
        obtain ⟨⟨u,es⟩,tail,val⟩ := Option.bind_eq_some_iff.mp rest
        cases Option.some.inj val
        exact .step (.exec (by simpa using running) fetch pure) (ih tail)

def answer := (run (default : Program) 9 initial).getD (initial,[])
private theorem walked : run (default : Program) 9 initial=some answer := by
  have ok : (run (default : Program) 9 initial).isSome=true := by decide +kernel
  unfold answer
  cases h : run (default : Program) 9 initial with
  | none => rw [h] at ok; contradiction
  | some _ => rfl

private theorem observations : scan (tags answer.2)= [(9,2,false),(9,3,false)] := by decide +kernel

theorem spoof : ∃ f tr, StepsTrace (default : Program) initial f tr ∧
    scan (tags tr)=[(9,2,false),(9,3,false)] ∧ accepts (index tr) 9=true ∧ ¬Nat.Prime 9 := by
  refine ⟨answer.1,answer.2,real_run walked,observations,?_,by decide⟩
  simp only [accepts,index,observations,Std.HashSet.mem_ofList]
  decide +kernel

#print axioms spoof
end RoundSeven.Control
