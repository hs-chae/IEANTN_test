import UnscaledTerms
import UnscaledOutsideTerms
import UnscaledAction
import ImmMemoryFormulaTransfer
import NarrowMemoryTransfer
import WritebackComparison

namespace HOLBridge.Physical.UnscaledRow
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.Ports
open HOLBridge.Unscaled (Kind word address)
open HOLBridge.FamilyMemory (bytesAt ready)
set_option maxRecDepth 64000
set_option maxHeartbeats 1600000

inductive Shared where
  | narrow (half sign b : Bool)
  | wide (w b : Bool)

def code : Shared → Kind | .narrow h sg b => .narrow h sg b | .wide w b => .wide w b

macro "cases_access" a:Lean.Parser.Tactic.elimTarget : tactic => `(tactic| (
  cases $a
  case' narrow h sg b => cases h <;> cases sg <;> cases b
  case' wide w b => cases w <;> cases b))
def original : Shared → Expr [] P
  | .narrow false false false => uBstore
  | .narrow false false true => uBload
  | .narrow false true false => uBsignedX
  | .narrow false true true => uBsignedW
  | .narrow true false false => uHstore
  | .narrow true false true => uHload
  | .narrow true true false => uHsignedX
  | .narrow true true true => uHsignedW
  | .wide false false => uWstore
  | .wide false true => uWload
  | .wide true false => uXstore
  | .wide true true => uXload

def guard : Shared → Expr [] (I ⇒ₚ Disp9 ⇒ₚ I ⇒ₚ St ⇒ₚ St ⇒ₚ P)
  | .narrow false false false => uBstoreGuard
  | .narrow false false true => uBloadGuard
  | .narrow false true false => uBsignedXGuard
  | .narrow false true true => uBsignedWGuard
  | .narrow true false false => uHstoreGuard
  | .narrow true false true => uHloadGuard
  | .narrow true true false => uHsignedXGuard
  | .narrow true true true => uHsignedWGuard
  | .wide false false => uWstoreGuard
  | .wide false true => uWloadGuard
  | .wide true false => uXstoreGuard
  | .wide true true => uXloadGuard

def outcome : Shared → Expr [] (I ⇒ₚ Disp9 ⇒ₚ I ⇒ₚ St ⇒ₚ St ⇒ₚ P)
  | .narrow false false false => uBstoreOutcome
  | .narrow false false true => uBloadOutcome
  | .narrow false true false => uBsignedXOutcome
  | .narrow false true true => uBsignedWOutcome
  | .narrow true false false => uHstoreOutcome
  | .narrow true false true => uHloadOutcome
  | .narrow true true false => uHsignedXOutcome
  | .narrow true true true => uHsignedWOutcome
  | .wide false false => uWstoreOutcome
  | .wide false true => uWloadOutcome
  | .wide true false => uXstoreOutcome
  | .wide true true => uXloadOutcome

def numeral (a : Shared) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) : Nat :=
  (Unscaled.high (code a)).toNat * 2^21 + (i.toNat*4096+(n.toNat*32+d.toNat))

private theorem cat (x : BitVec j) (y : BitVec k) : (x++y).toNat=x.toNat*2^k+y.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]

theorem numeric (a : Shared) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) :
    numeral a n i d=(word (code a) n i d).toNat := by
  simp only [numeral,word,@cat 27 5,@cat 22 5,@cat 20 2,@cat 11 9,BitVec.toNat_ofNat]
  omega

theorem guard_iff (a : Shared) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s t : State) :
    interpret (guard a) R n i d s t ↔ bytesAt s.arch (word (code a) n i d) := by
  have form : interpret (guard a) R n i d s t ↔
      MulFamily.byteGuard s.arch (BitVec.ofNat 32 (numeral a n i d)) := by cases_access a <;> rfl
  rw [form,numeric,BitVec.ofNat_toNat,BitVec.setWidth_eq,MulFamily.byteGuard_iff]

private def wires (a : Shared) (l8 : RegMemory.Lanes8) (l4 : RegMemory.Lanes4)
    (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s t : State) : Prop := match a with
  | .narrow h sg b => Narrow.postAt h sg b (address s.arch n i) d s=t
  | .wide w b => ImmMemory.wires l8 l4 w b (s.arch.regs n) (i.signExtend 64) d s t

theorem exact_wires (a : Shared) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s t : State) :
    interpret (outcome a) R n i d s t ↔ s.arch.pc.toNat%4=0 ∧
      (ready s.arch n → wires a laneValue Word32Bus.laneValue n i d s t) := by
  let l8 := fun (v : BitVec 64) (j : BitVec 3) => BitVec.ofNat 8 ((v.toNat/2^(8*j.toNat))%2^8)
  let l4 := fun (v : BitVec 32) (j : BitVec 2) => BitVec.ofNat 8 ((v.toNat/2^(8*j.toNat))%2^8)
  have same8 : l8=laneValue := by funext v j; apply BitVec.eq_of_toNat_eq; simp [l8,laneValue,Nat.shiftRight_eq_div_pow]
  have same4 : l4=Word32Bus.laneValue := by funext v j; apply BitVec.eq_of_toNat_eq; simp [l4,Word32Bus.laneValue,Nat.shiftRight_eq_div_pow]
  rw [←same8,←same4]
  cases_access a <;> rfl

def event (k : Kind) (a : BitVec 64) : EventPorts.Payload := match k with
  | .narrow h sg b => Narrow.event h sg b a
  | .wide w b => RegMemory.event w b a
  | .outside _ _ => .inl (.inl (a,4))

theorem outcome_iff [VmMeta Meta] (a : Shared) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 9)
    (d : BitVec 5) (s : CpuState O Meta) (hist : History) (t : State) :
    let ea := address (dm s) n i
    interpret (outcome a) R n i d ⟨dm s,hist⟩ t ↔ s.pc.toNat%4=0 ∧
      (ready (dm s) n → t=⟨dm (Unscaled.result (code a) s ea d),event (code a) ea::hist⟩) := by
  rw [exact_wires]
  apply and_congr Iff.rfl
  apply imp_congr_right
  intro _
  cases a with
  | narrow h sg b =>
    simp only [wires,Narrow.post_at,code,Unscaled.result,event]
    exact eq_comm
  | wide w b => exact ImmMemory.wires_unique w b s hist (dm s |>.regs n) (i.signExtend 64) d t

def outside (r : BitVec 32) := r &&& 0xbfa00c00#32=0xb8800000#32

theorem outside_iff (R : State → State → Prop) : interpret outsideUnscaled R ↔
    ∀ w s t, outside w ∧ bytesAt s.arch w → ¬R s t := by
  rw [outsideUnscaled_structure]
  have gd (w : BitVec 32) (s t : State) : interpret outsideUnscaledGuard R w s t ↔ outside w ∧ bytesAt s.arch w := by
    change (_ ∧ MulFamily.byteGuard s.arch w) ↔ _
    rw [MulFamily.byteGuard_iff]
    rfl
  constructor
  · intro law w s t img st
    exact (law w s t ((gd ..).mpr img)).mp st
  · intro law w s t img
    exact ⟨law w s t ((gd ..).mp img),fun f => False.elim f⟩

#print axioms exact_wires
#print axioms outcome_iff
#print axioms outside_iff
end HOLBridge.Physical.UnscaledRow
