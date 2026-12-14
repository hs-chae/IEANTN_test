import OriginalClosure.FPControlExecute
import OriginalClosure.ScalarFetch

namespace OriginalClosure.FPControl
open FreshFP SemanticFP

def cmpRow (raw : Option (BitVec 32)) (n m : Nat) : Bool :=
  raw==some (regWord (BitVec.ofNat 5 n) (BitVec.ofNat 5 m)) && n<32 && m<32

def selRow (raw : Option (BitVec 32)) (d n m c : Nat) : Bool :=
  raw==some (selWord (BitVec.ofNat 5 d) (BitVec.ofNat 5 n) (BitVec.ofNat 5 m) (BitVec.ofNat 4 c)) &&
    d<32 && n<32 && m<32 && c<16

def row (im : Image) (i : Nat) : Option Strict.Op → Bool
  | some (.cmp n m) => cmpRow (Scalar.wordAt im i) n m
  | some (.select d n m c) => selRow (Scalar.wordAt im i) d n m c
  | _ => true

set_option maxRecDepth 131072
set_option maxHeartbeats 10000000
theorem strict_image : Scalar.bound (row strictNu) (Strict.table strictNu)=true := by
  rw [Strict.checkedDecode]
  decide +kernel

def regs (s : Strict.State) (i : Nat) (j : Fin 2) : UInt64 := if j=0 then s.v[i]! else 0

def cmpStep (raw : Option (BitVec 32)) (choice : Bool) (s : Strict.State) : Option Strict.State := do
  let w ← raw
  let .compared (.done flags fpsr) ← run (Scalar.profile choice) .compareRegs w (regs s) (by decide) s.flags s.fpsr
    | none
  return {s with pc := s.pc+4,flags,fpsr}

def selStep (raw : Option (BitVec 32)) (choice : Bool) (s : Strict.State) : Option Strict.State := do
  let w ← raw
  let .selected d dst flags fpsr ← run (Scalar.profile choice) .select w (regs s) (by decide) s.flags s.fpsr
    | none
  return {s with pc := s.pc+4,v := s.v.set! d (dst 0),flags,fpsr}

theorem cmp_checked {raw n m} (bound : cmpRow raw n m=true) (choice : Bool) (s : Strict.State)
    {a b} (ha : Arm.unpack64 s.v[n]! = some a) (hb : Arm.unpack64 s.v[m]! = some b) :
    cmpStep raw choice s=(CompareSource.fixed s.v[n]! s.v[m]!).map
      (fun flags => {s with pc := s.pc+4,flags}) := by
  simp only [cmpRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at bound
  obtain ⟨⟨bytes,hn⟩,hm⟩ := bound
  have answer := fixed_restrict s.v[n]! s.v[m]! s.fpsr
  simp only [UnpackSource.operand_eq,ha,hb] at answer
  have hn' : (BitVec.ofNat 5 n).toNat=n := Nat.mod_eq_of_lt hn
  have hm' : (BitVec.ofNat 5 m).toNat=m := Nat.mod_eq_of_lt hm
  have effect := reg_run (Scalar.profile choice) (BitVec.ofNat 5 n) (BitVec.ofNat 5 m) (regs s)
    (by decide) s.flags s.fpsr Scalar.el0_open
  simp only [hn',hm',regs,Scalar.profile] at effect
  simp [cmpStep,bytes,Scalar.profile,effect]

  revert answer
  cases val : compareEffect s.v[n]! s.v[m]! true 0 s.fpsr <;>
    cases hh : CompareSource.fixed s.v[n]! s.v[m]! <;> simp_all

theorem sel_checked {raw d n m c} (bound : selRow raw d n m c=true) (choice : Bool) (s : Strict.State) :
    selStep raw choice s=some {s with pc := s.pc+4, v := s.v.set! d (if Arm.condHolds c s.flags then s.v[n]! else s.v[m]!)} := by
  simp only [selRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at bound
  obtain ⟨⟨⟨⟨bytes,hd⟩,hn⟩,hm⟩,hc⟩ := bound
  have hd' : (BitVec.ofNat 5 d).toNat=d := Nat.mod_eq_of_lt hd
  have hn' : (BitVec.ofNat 5 n).toNat=n := Nat.mod_eq_of_lt hn
  have hm' : (BitVec.ofNat 5 m).toNat=m := Nat.mod_eq_of_lt hm
  have hc' : (BitVec.ofNat 4 c).toNat=c := Nat.mod_eq_of_lt hc
  have effect := select_run (Scalar.profile choice) (BitVec.ofNat 5 d) (BitVec.ofNat 5 n)
    (BitVec.ofNat 5 m) (BitVec.ofNat 4 c) (regs s) (by decide) s.flags s.fpsr Scalar.el0_open
  rw [hd',hn',hm',hc'] at effect
  simp only [Scalar.profile] at effect
  simp [selStep,bytes,effect,Scalar.profile,Scalar.low128,regs]

end OriginalClosure.FPControl
