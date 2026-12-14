import LCMClosure.TrialCover

namespace RoundSeven
open Arm64 FreshTransfer
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000

inductive Token where
  | pc (addr : BitVec 64)
  | div (numerator denominator : BitVec 64)
  deriving DecidableEq, BEq, Repr

def token : Effect → Option Token
  | .pc p => some (.pc p)
  | .divOp .W64 false n d => some (.div n d)
  | _ => none

def tags (tr : List Effect) := tr.filterMap token

def data (i : Fin 41) (s : State) : Option Token :=
  match dmInstr i with
  | .dataProc2 .W64 .UDIV _ n d => some (.div (s.readReg64 n) (s.readReg64 d))
  | _ => none

private theorem erase_nonDit (s t : State) (ins : Instr) :
    tags (instEffects s t ins) = tags (instEffectsBase s t ins) := by
  unfold instEffects
  split
  · rfl
  · dsimp only
    cases nonDitDataVals s t ins (instEffectsBase s t ins) <;> simp [tags,token]

/-- This includes the data processing, branch and memory complements at all 41 real sites. -/
theorem site_tags (p : Program) (s t : State) (i : Fin 41)
    (fetch : p.fetchMem s.mem s.pc = some (dmInstr i)) :
    tags (stepEffects p s t) = .pc s.pc :: (data i s).toList := by
  have head : tags (stepEffects p s t) = .pc s.pc :: tags (instEffectsBase s t (dmInstr i)) := by
    rw [stepEffects,fetch,←erase_nonDit]; rfl
  rw [head]; congr 1
  fin_cases i <;> first | rfl | (simp only [data,dmInstr,instEffectsBase]; split_ifs <;> rfl)

def window (loc : BitVec 64) (tail : List Token) : Option (BitVec 64 × BitVec 64 × Bool) :=
  if loc=0x400054 then
    match tail with
    | .div n d :: .pc sub :: .pc cb :: .pc target :: _ =>
      if sub=0x400058 ∧ cb=0x40005c then
        if target=0x400060 then some (n,d,false) else
        if target=0x400074 then some (n,d,true) else none
      else none
    | _ => none
  else none

def scan : List Token → List (BitVec 64 × BitVec 64 × Bool)
  | [] => []
  | .pc a :: rest => (window a rest).toList ++ scan rest
  | .div _ _ :: rest => scan rest

end RoundSeven
