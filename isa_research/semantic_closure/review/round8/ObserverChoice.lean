import Visible

namespace RoundEight.ObserverChoice
open RoundSeven
open Arm64 FreshTransfer
open FreshA64.Application (stop CodeLoaded)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- An observer retaining every instruction address and every data-access direction,
    address and length. Division operands and ALU data are erased. -/
inductive View where
  | pc (address : BitVec 64)
  | read (address : BitVec 64) (bytes : Nat)
  | write (address : BitVec 64) (bytes : Nat)
  deriving DecidableEq, Repr

def observe : Effect → Option View
  | .pc a => some (.pc a)
  | .memRead a k => some (.read a k)
  | .memWrite a k => some (.write a k)
  | _ => none

def start (q : BitVec 64) : State :=
  { os := {}, pc := 0x400054, dit := true
    regs := ⟨fun r => if r=11 then q else if r=12 then 2 else if r=4 then 0x420008
                       else if r=30 then stop.toBitVec else 0⟩
    mem := Mem.ofFn (fun a => (FreshA64.producerMem (.ofBitVec a)).toBitVec)
      (fun a => if FreshTransfer.onlyOutput (.ofBitVec a) then some Perm.rw else some Perm.rx) }

private def sites : List (Fin 41) := [21,22,23,24,25,26,27,28,33,34,35,36,40]

private def replay (p : Program) (s : State) : List (Fin 41) → State × List Effect
  | [] => (s, [])
  | i :: rest =>
    let t := execInstPure (dmInstr i) s
    let (u,tr) := replay p t rest
    (u,stepEffects p s t ++ tr)

private def valid (p : Program) (s : State) : List (Fin 41) → Bool
  | [] => true
  | i :: rest =>
    decide (s.pc=(site i).toBitVec ∧ s.status=.Running ∧ p.fetchMem s.mem s.pc=some (dmInstr i))
      && decide (∀ j : Fin 41, FreshA64.fetch (project s).mem (FreshA64.Application.base + (4*j.val).toUInt64)
           = FreshA64.Application.words[j.val]!)
      && decide (∀ j : Fin 41, s.mem.canExec (site j).toBitVec 4=true)
      && decide (∀ k : Fin 512, s.mem.canWrite (slot k).toBitVec 8=true)
      && valid p (execInstPure (dmInstr i) s) rest

private theorem authentic (p : Program) (s : State) (is : List (Fin 41)) (ok : valid p s is=true) :
    Auth p s (replay p s is).1 (replay p s is).2 := by
  induction is generalizing s with
  | nil => exact .refl _
  | cons i is ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨pc,run,hf⟩,img⟩,code⟩,outputs⟩,tail⟩ := ok
    exact .step i pc run img ⟨code,outputs⟩ hf (.exec run hf (decodes i).2.2) (ih _ tail)

private def result (q : BitVec 64) := replay (default : Program) (start q) sites

private theorem valid_five : valid (default : Program) (start 5) sites=true := by decide +kernel
private theorem valid_seven : valid (default : Program) (start 7) sites=true := by decide +kernel

private theorem hit_five : (result 5).1.pc=stop.toBitVec := by decide +kernel
private theorem hit_seven : (result 7).1.pc=stop.toBitVec := by decide +kernel

private theorem collision : (result 5).2.filterMap observe = (result 7).2.filterMap observe := by decide +kernel

private theorem exhibits_five : scan (tags (result 5).2)=[(5,2,false)] := by decide +kernel
private theorem exhibits_seven : scan (tags (result 7).2)=[(7,2,false)] := by decide +kernel

private theorem distinguishes : sparse (index (result 5).2) 5=true ∧ sparse (index (result 7).2) 5=false := by
  simp only [sparse, index, exhibits_five, exhibits_seven, Std.HashSet.mem_ofList]
  decide +kernel

/-- Even the entire first-return sequence of PCs and memory accesses does not determine
    whether the original chronological certificate for 5 was present. Both initial states
    start at the trial site of the genuine mapped image. -/
theorem same_view_different_evidence :
    ∃ s₁ f₁ tr₁ s₂ f₂ tr₂, Auth (default : Program) s₁ f₁ tr₁ ∧ Auth (default : Program) s₂ f₂ tr₂ ∧
      RoundSix.First (default : Program) s₁ f₁ tr₁ ∧ RoundSix.First (default : Program) s₂ f₂ tr₂ ∧
      tr₁.filterMap observe=tr₂.filterMap observe ∧ scan (tags tr₁)=[(5,2,false)] ∧
      scan (tags tr₂)=[(7,2,false)] ∧ sparse (index tr₁) 5=true ∧ sparse (index tr₂) 5=false := by
  have a := authentic _ _ _ valid_five
  have b := authentic _ _ _ valid_seven
  exact ⟨_,_,_,_,_,_,a,b,first_of_auth a hit_five,first_of_auth b hit_seven,
    collision,exhibits_five,exhibits_seven,distinguishes⟩

/-- No classifier can recover the sparse receipt acceptance from these observations on all
    authenticated first-return paths. This concerns evidence occurrence for the queried
    candidate; primality itself is of course a property of the candidate alone. -/
theorem no_observer_classifier :
    ¬ ∃ read : List View → Nat → Bool, ∀ {s f tr}, Auth (default : Program) s f tr →
      RoundSix.First (default : Program) s f tr → ∀ n, read (tr.filterMap observe) n=sparse (index tr) n := by
  rintro ⟨read,faithful⟩
  obtain ⟨_,_,_,_,_,_,left,right,first,other,equal,_,_,pos,neg⟩ := same_view_different_evidence
  have a := faithful left first 5
  have b := faithful right other 5
  rw [equal,b,pos,neg] at a
  contradiction

#print axioms same_view_different_evidence
#print axioms no_observer_classifier
end RoundEight.ObserverChoice
