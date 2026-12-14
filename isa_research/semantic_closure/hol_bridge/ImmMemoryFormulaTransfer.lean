import ImmMemoryFormulaTerms
import RegMemoryFormulaTransfer
import ImmMemoryAction

namespace HOLBridge.Physical.ImmMemory
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.Ports
open HOLBridge.FamilyMemory (ready zr updated bytesAt)
open HOLBridge.ImmediateMemory (word)
open RegMemory (Lanes8 Lanes4 ByteMap dataPort resultState)
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000

def original (w b : Bool) := if w then (if b then immXldr else immXstr) else (if b then immWldr else immWstr)
def guard (w b : Bool) := if w then (if b then immXldrGuard else immXstrGuard) else (if b then immWldrGuard else immWstrGuard)
def outcome (w b : Bool) := if w then (if b then immXldrOutcome else immXstrOutcome) else (if b then immWldrOutcome else immWstrOutcome)

def numeral (w b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) :=
  (if w then (if b then 4181721088 else 4177526784) else (if b then 3107979264 else 3103784960)) +
  (i.toNat*1024+(n.toNat*32+d.toNat))

private theorem cat (x : BitVec j) (y : BitVec k) : (x++y).toNat=x.toNat*2^k+y.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]

theorem numeric (w b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) :
    numeral w b n i d=(word w b n i d).toNat := by
  unfold word
  simp only [@cat 27 5,@cat 22 5,@cat 10 12]
  cases w <;> cases b <;> simp [numeral] <;> omega

theorem guard_iff (w b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) (s t : State) :
    interpret (guard w b) R n i d s t ↔ bytesAt s.arch (word w b n i d) := by
  have form : interpret (guard w b) R n i d s t ↔
      MulFamily.byteGuard s.arch (BitVec.ofNat 32 (numeral w b n i d)) := by cases w <;> cases b <;> rfl
  rw [form,numeric,BitVec.ofNat_toNat,BitVec.setWidth_eq,MulFamily.byteGuard_iff]

private def connect (l8 : Lanes8) (l4 : Lanes4) (w b : Bool) (base off : BitVec 64) (d : BitVec 5) (s t : State)
    (a p v : BitVec 64) (m : ByteMap) :=
  move.eval (Env.nil (φ := sourceMoveTypes)) (addGraph base off) (addGraph s.arch.pc 4)
    (dataPort l8 l4 w b s d) (resultState w b s d) t a p v m
private def wires (l8 : Lanes8) (l4 : Lanes4) (w b : Bool) (base off : BitVec 64) (d : BitVec 5) (s t : State) :=
  let port := connect l8 l4 w b base off d s t
  if w then ∃ a p v z, port a p v z else ∃ a p, ∃ v : BitVec 32, ∃ z, port a p (v.zeroExtend 64) z

private theorem offset_eq (w : Bool) (i : BitVec 12) :
    BitVec.ofNat 64 (i.toNat*(if w then 8 else 4))=ImmediateMemory.offset w i := by
  apply BitVec.eq_of_toNat_eq
  cases w <;> simp [ImmediateMemory.offset,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (Nat.lt_trans i.isLt (by decide : 2^12<2^64))]

private theorem exact_wires (w b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 12)
    (d : BitVec 5) (s t : State) : interpret (outcome w b) R n i d s t ↔ s.arch.pc.toNat%4=0 ∧
      (ready s.arch n → wires laneValue Word32Bus.laneValue w b (s.arch.regs n) (ImmediateMemory.offset w i) d s t) := by
  let l8 := fun (v : BitVec 64) (j : BitVec 3) => BitVec.ofNat 8 ((v.toNat/2^(8*j.toNat))%2^8)
  let l4 := fun (v : BitVec 32) (j : BitVec 2) => BitVec.ofNat 8 ((v.toNat/2^(8*j.toNat))%2^8)
  have same8 : l8=laneValue := by funext v j; apply BitVec.eq_of_toNat_eq; simp [l8,laneValue,Nat.shiftRight_eq_div_pow]
  have same4 : l4=Word32Bus.laneValue := by funext v j; apply BitVec.eq_of_toNat_eq; simp [l4,Word32Bus.laneValue,Nat.shiftRight_eq_div_pow]
  rw [←same8,←same4,←offset_eq]
  cases w <;> cases b <;> rfl

theorem outcome_static (w b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 12)
    (d : BitVec 5) (s t : State) : interpret (outcome w b) R n i d s t ↔
    interpret (outcome w b) (fun _ _ => False) n i d s t := (exact_wires ..).trans (exact_wires ..).symm

private theorem unpack_wires (w b : Bool) (base off : BitVec 64) (d : BitVec 5) (s t : State) :
    wires laneValue Word32Bus.laneValue w b base off d s t ↔
    let data := dataPort laneValue Word32Bus.laneValue w b s d (base+off)
    let post := resultState w b s d (base+off) (s.arch.pc+4)
    if w then ∃ v z, data v z ∧ t=post v z else ∃ v : BitVec 32, ∃ z, data (v.zeroExtend 64) z ∧ t=post (v.zeroExtend 64) z := by
  have wire (a p v : BitVec 64) (m : ByteMap) :=
    (Logic.move_iff sourceMoveTypes (addGraph base off) (addGraph s.arch.pc 4)
      (dataPort laneValue Word32Bus.laneValue w b s d) (resultState w b s d) t a p v m)
  cases w <;> simp only [wires,connect,Bool.false_eq_true,↓reduceIte,wire,addGraph_iff]
  all_goals constructor
  all_goals first
    | (rintro ⟨a,p,v,z,rfl,rfl,data,post⟩; exact ⟨v,z,data,post⟩)
    | (rintro ⟨v,z,data,post⟩; exact ⟨_,_,v,z,rfl,rfl,data,post⟩)

private theorem loaded [VmMeta Meta] (w : Bool) (s : CpuState O Meta) (h : History) (d : BitVec 5) (a : BitVec 64) :
    resultState w true ⟨dm s,h⟩ d a (s.pc+4) (if w then s.mem.read64 a else (s.mem.read32 a).zeroExtend 64) s.mem.read8 =
    ⟨dm (RegisterOffset.doneState w true s a d),RegMemory.event w true a::h⟩ := by
  cases w <;> exact congrArg (fun r => (⟨⟨s.pc+4,r,(dm s).vectors,(dm s).flags,s.mem.read8⟩,
    RegMemory.event _ true a::h⟩ : State)) (FamilyMemory.update_read s d _).symm

private theorem stored [VmMeta Meta] (w : Bool) (s : CpuState O Meta) (h : History) (d : BitVec 5) (a : BitVec 64) :
    let v := s.readReg64 (Reg.fromZRBits d)
    resultState w false ⟨dm s,h⟩ d a (s.pc+4) v (if w then (s.mem.write64 a v).read8
      else (s.mem.write32 a (v.truncate 32)).read8) =
    ⟨dm (RegisterOffset.doneState w false s a d),RegMemory.event w false a::h⟩ := by cases w <;> rfl

private theorem wires_unique [VmMeta Meta] (w b : Bool) (s : CpuState O Meta) (h : History)
    (base off : BitVec 64) (d : BitVec 5) (t : State) :
    wires laneValue Word32Bus.laneValue w b base off d ⟨dm s,h⟩ t ↔
    t=⟨dm (RegisterOffset.doneState w b s (base+off) d),RegMemory.event w b (base+off)::h⟩ := by
  rw [unpack_wires]
  let a := base+off
  have trunc (v : BitVec 32) : (v.zeroExtend 64).truncate 32=v := by bv_normalize
  cases w <;> cases b
  · change (∃ v : BitVec 32, ∃ z, (Word32Bus.storeGraph a ((v.zeroExtend 64).truncate 32) s.mem.read8 z ∧
        (v.zeroExtend 64).truncate 32=(zr (dm s) d).truncate 32) ∧ t=_) ↔ _
    simp only [trunc,Word32Bus.write32_graph,←FamilyMemory.zr_read]
    constructor
    · rintro ⟨v,z,⟨rfl,rfl⟩,rfl⟩
      exact stored false s h d a
    · rintro rfl
      exact ⟨_,_,⟨rfl,rfl⟩,(stored false s h d a).symm⟩
  · change (∃ v : BitVec 32, ∃ z, (Word32Bus.storeGraph a ((v.zeroExtend 64).truncate 32) s.mem.read8 s.mem.read8 ∧
        z=s.mem.read8) ∧ t=_) ↔ _
    simp only [trunc,Word32Bus.read32_graph s.mem a]
    constructor
    · rintro ⟨v,z,⟨rfl,rfl⟩,rfl⟩
      exact loaded false s h d a
    · rintro rfl
      exact ⟨_,_,⟨rfl,rfl⟩,(loaded false s h d a).symm⟩
  · change (∃ v z, (storeGraph a v s.mem.read8 z ∧ v=zr (dm s) d) ∧ t=_) ↔ _
    simp only [write64_graph,←FamilyMemory.zr_read]
    constructor
    · rintro ⟨v,z,⟨rfl,rfl⟩,rfl⟩
      exact stored true s h d a
    · rintro rfl
      exact ⟨_,_,⟨rfl,rfl⟩,(stored true s h d a).symm⟩
  · change (∃ v z, (storeGraph a v s.mem.read8 s.mem.read8 ∧ z=s.mem.read8) ∧ t=_) ↔ _
    simp only [read64_graph s.mem a]
    constructor
    · rintro ⟨v,z,⟨rfl,rfl⟩,rfl⟩
      exact loaded true s h d a
    · rintro rfl
      exact ⟨_,_,⟨rfl,rfl⟩,(loaded true s h d a).symm⟩

theorem outcome_iff [VmMeta Meta] (w b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 12)
    (d : BitVec 5) (s : CpuState O Meta) (h : History) (t : State) :
    let a := ImmediateMemory.address w i (dm s) n
    interpret (outcome w b) R n i d ⟨dm s,h⟩ t ↔ s.pc.toNat%4=0 ∧ (ready (dm s) n →
      t=⟨dm (RegisterOffset.doneState w b s a d),RegMemory.event w b a::h⟩) := by
  rw [exact_wires,wires_unique]
  rfl

#print axioms guard_iff
#print axioms outcome_iff
end HOLBridge.Physical.ImmMemory
