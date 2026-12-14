import WritebackTerms
import RegMemoryFormulaTransfer
import WritebackAction

namespace HOLBridge.Physical.WB
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.Ports
open HOLBridge.FamilyMemory (ready zr updated bytesAt)
open HOLBridge.Writeback (word newBase address separate)
open RegMemory (Lanes8 Lanes4 ByteMap dataPort resultState)
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000

def original (pre w b : Bool) :=
  if pre then (if w then (if b then preXldr else preXstr) else (if b then preWldr else preWstr))
  else (if w then (if b then postXldr else postXstr) else (if b then postWldr else postWstr))
def guard (pre w b : Bool) :=
  if pre then (if w then (if b then preXldrGuard else preXstrGuard) else (if b then preWldrGuard else preWstrGuard))
  else (if w then (if b then postXldrGuard else postXstrGuard) else (if b then postWldrGuard else postWstrGuard))
def outcome (pre w b : Bool) :=
  if pre then (if w then (if b then preXldrOutcome else preXstrOutcome) else (if b then preWldrOutcome else preWstrOutcome))
  else (if w then (if b then postXldrOutcome else postXstrOutcome) else (if b then postWldrOutcome else postWstrOutcome))

def numeral (pre w b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) : Nat :=
  (if pre then (if w then (if b then 4164946944 else 4160752640) else (if b then 3091205120 else 3087010816)) else (if w then (if b then 4164944896 else 4160750592) else (if b then 3091203072 else 3087008768))) + (i.toNat*4096+(n.toNat*32+d.toNat))

private theorem cat (x : BitVec j) (y : BitVec k) : (x++y).toNat=x.toNat*2^k+y.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]

theorem numeric (pre w b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) :
    numeral pre w b n i d=(word pre w b n i d).toNat := by
  unfold word
  simp only [@cat 27 5,@cat 22 5,@cat 20 2,@cat 11 9]
  cases pre <;> cases w <;> cases b <;> simp [numeral,Writeback.high,Writeback.tag] <;> omega

theorem guard_iff (pre w b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s t : State) :
    interpret (guard pre w b) R n i d s t ↔ bytesAt s.arch (word pre w b n i d) := by
  have form : interpret (guard pre w b) R n i d s t ↔
      MulFamily.byteGuard s.arch (BitVec.ofNat 32 (numeral pre w b n i d)) := by cases pre <;> cases w <;> cases b <;> rfl
  rw [form,numeric,BitVec.ofNat_toNat,BitVec.setWidth_eq,MulFamily.byteGuard_iff]

def updatedBase (n : BitVec 5) (x : BitVec 64) (s : State) : State :=
  ⟨{s.arch with regs:=fun j => if j=n then x else s.arch.regs j},s.history⟩

private def result (n : BitVec 5) (x : BitVec 64) (w b : Bool) (s : State) (d : BitVec 5)
    (a p v : BitVec 64) (z : ByteMap) : State := updatedBase n x (resultState w b s d a p v z)

private def connect (l8 : Lanes8) (l4 : Lanes4) (w b : Bool) (base off x : BitVec 64) (n d : BitVec 5) (s t : State)
    (a p v : BitVec 64) (m : ByteMap) :=
  move.eval (Env.nil (φ := sourceMoveTypes)) (addGraph base off) (addGraph s.arch.pc 4)
    (dataPort l8 l4 w b s d) (result n x w b s d) t a p v m
private def wires (l8 : Lanes8) (l4 : Lanes4) (w b : Bool) (base off x : BitVec 64) (n d : BitVec 5) (s t : State) :=
  let port := connect l8 l4 w b base off x n d s t
  if w then ∃ a p v z, port a p v z else ∃ a p, ∃ v : BitVec 32, ∃ z, port a p (v.zeroExtend 64) z

private theorem exact_wires (pre w b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 9)
    (d : BitVec 5) (s t : State) : interpret (outcome pre w b) R n i d s t ↔ s.arch.pc.toNat%4=0 ∧
      (ready s.arch n ∧ separate n d → wires laneValue Word32Bus.laneValue w b (s.arch.regs n) (if pre then i.signExtend 64 else 0) (newBase s.arch n i) n d s t) := by
  let l8 := fun (v : BitVec 64) (j : BitVec 3) => BitVec.ofNat 8 ((v.toNat/2^(8*j.toNat))%2^8)
  let l4 := fun (v : BitVec 32) (j : BitVec 2) => BitVec.ofNat 8 ((v.toNat/2^(8*j.toNat))%2^8)
  have same8 : l8=laneValue := by funext v j; apply BitVec.eq_of_toNat_eq; simp [l8,laneValue,Nat.shiftRight_eq_div_pow]
  have same4 : l4=Word32Bus.laneValue := by funext v j; apply BitVec.eq_of_toNat_eq; simp [l4,Word32Bus.laneValue,Nat.shiftRight_eq_div_pow]
  rw [←same8,←same4]
  cases pre <;> cases w <;> cases b <;> rfl

theorem outcome_static (pre w b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 9)
    (d : BitVec 5) (s t : State) : interpret (outcome pre w b) R n i d s t ↔
    interpret (outcome pre w b) (fun _ _ => False) n i d s t := (exact_wires ..).trans (exact_wires ..).symm

private theorem unpack_wires (w b : Bool) (base off x : BitVec 64) (n d : BitVec 5) (s t : State) :
    wires laneValue Word32Bus.laneValue w b base off x n d s t ↔
    let data := dataPort laneValue Word32Bus.laneValue w b s d (base+off)
    let post := result n x w b s d (base+off) (s.arch.pc+4)
    if w then ∃ v z, data v z ∧ t=post v z else ∃ v : BitVec 32, ∃ z, data (v.zeroExtend 64) z ∧ t=post (v.zeroExtend 64) z := by
  have wire (a p v : BitVec 64) (m : ByteMap) :=
    (Logic.move_iff sourceMoveTypes (addGraph base off) (addGraph s.arch.pc 4)
      (dataPort laneValue Word32Bus.laneValue w b s d) (result n x w b s d) t a p v m)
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

private theorem lifted [VmMeta Meta] (s : CpuState O Meta) (n : BitVec 5) (x : BitVec 64) (h : History) :
    updatedBase n x ⟨dm s,h⟩=⟨dm (s.writeReg64 (Reg.fromSPBits n) x),h⟩ := by
  rw [Writeback.write_base]
  rfl

private theorem wires_unique [VmMeta Meta] (w b : Bool) (s : CpuState O Meta) (h : History)
    (base off x : BitVec 64) (n d : BitVec 5) (t : State) :
    wires laneValue Word32Bus.laneValue w b base off x n d ⟨dm s,h⟩ t ↔
    t=updatedBase n x ⟨dm (RegisterOffset.doneState w b s (base+off) d),RegMemory.event w b (base+off)::h⟩ := by
  rw [unpack_wires]
  let a := base+off
  have trunc (v : BitVec 32) : (v.zeroExtend 64).truncate 32=v := by bv_normalize
  cases w <;> cases b
  · change (∃ v : BitVec 32, ∃ z, (Word32Bus.storeGraph a ((v.zeroExtend 64).truncate 32) s.mem.read8 z ∧
        (v.zeroExtend 64).truncate 32=(zr (dm s) d).truncate 32) ∧ t=_) ↔ _
    simp only [trunc,Word32Bus.write32_graph,←FamilyMemory.zr_read]
    constructor
    · rintro ⟨v,z,⟨rfl,rfl⟩,rfl⟩
      exact congrArg (updatedBase n x) (stored false s h d a)
    · rintro rfl
      exact ⟨_,_,⟨rfl,rfl⟩,(congrArg (updatedBase n x) (stored false s h d a)).symm⟩
  · change (∃ v : BitVec 32, ∃ z, (Word32Bus.storeGraph a ((v.zeroExtend 64).truncate 32) s.mem.read8 s.mem.read8 ∧
        z=s.mem.read8) ∧ t=_) ↔ _
    simp only [trunc,Word32Bus.read32_graph s.mem a]
    constructor
    · rintro ⟨v,z,⟨rfl,rfl⟩,rfl⟩
      exact congrArg (updatedBase n x) (loaded false s h d a)
    · rintro rfl
      exact ⟨_,_,⟨rfl,rfl⟩,(congrArg (updatedBase n x) (loaded false s h d a)).symm⟩
  · change (∃ v z, (storeGraph a v s.mem.read8 z ∧ v=zr (dm s) d) ∧ t=_) ↔ _
    simp only [write64_graph,←FamilyMemory.zr_read]
    constructor
    · rintro ⟨v,z,⟨rfl,rfl⟩,rfl⟩
      exact congrArg (updatedBase n x) (stored true s h d a)
    · rintro rfl
      exact ⟨_,_,⟨rfl,rfl⟩,(congrArg (updatedBase n x) (stored true s h d a)).symm⟩
  · change (∃ v z, (storeGraph a v s.mem.read8 s.mem.read8 ∧ z=s.mem.read8) ∧ t=_) ↔ _
    simp only [read64_graph s.mem a]
    constructor
    · rintro ⟨v,z,⟨rfl,rfl⟩,rfl⟩
      exact congrArg (updatedBase n x) (loaded true s h d a)
    · rintro rfl
      exact ⟨_,_,⟨rfl,rfl⟩,(congrArg (updatedBase n x) (loaded true s h d a)).symm⟩

theorem outcome_iff [VmMeta Meta] (pre w b : Bool) (R : State → State → Prop) (n : BitVec 5) (i : BitVec 9)
    (d : BitVec 5) (s : CpuState O Meta) (h : History) (t : State) :
    let a := address pre (dm s) n i
    interpret (outcome pre w b) R n i d ⟨dm s,h⟩ t ↔ s.pc.toNat%4=0 ∧ (ready (dm s) n ∧ separate n d →
      t=⟨dm (Writeback.finish pre w b n i d s),RegMemory.event w b a::h⟩) := by
  rw [exact_wires,wires_unique,lifted]
  rfl

#print axioms guard_iff
#print axioms outcome_iff
end HOLBridge.Physical.WB
