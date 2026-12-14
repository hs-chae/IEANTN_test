import MultiplySimulation

namespace HOLBridge.Multiply.PrimeCover
open Arm64 HOLBridge.DeepMind HOLBridge.StatePorts
open HOLBridge.FamilyMemory (zr bytesAt)

inductive Site where | high | add | sub

def address : Site → BitVec 64
  | .high => 0x40002c | .add => 0x400038 | .sub => 0x400058

def physical : Site → BitVec 32
  | .high => 0x9bc87d2b | .add => 0x9b09290b | .sub => 0x9b0cadad

def kind : Site → Kind
  | .high => .high false | .add => .acc true false | .sub => .acc true true

def rn : Site → BitVec 5 | .high => 9 | .add => 8 | .sub => 13
def rm : Site → BitVec 5 | .high => 8 | .add => 9 | .sub => 12
def rd : Site → BitVec 5 | .high | .add => 11 | .sub => 13
def ra : Site → BitVec 5 | .high => 31 | .add => 10 | .sub => 11

def natural (site : Site) (s : Arch) : Nat :=
  let r (i : BitVec 5) := (s.regs i).toNat
  match site with
  | .high => r 9*r 8/2^64
  | .add => (r 10+r 8*r 9)%2^64
  | .sub => (((r 11:Int)-(r 13:Int)*(r 12:Int)) % (2^64:Int)).toNat

theorem field_words (site : Site) :
    word (kind site) (rn site) (rm site) (rd site) (ra site)=physical site := by
  cases site <;> decide

theorem destination (s : CpuState O V) (site : Site) :
    ((dm (doneState s (kind site) (rn site) (rm site) (rd site) (ra site))).regs (rd site)).toNat=natural site (dm s) := by
  let v:=result (kind site) (zr (dm s) (rn site)) (zr (dm s) (rm site)) (zr (dm s) (ra site))
  have reg := congrFun (FamilyMemory.update_read s (rd site) v) (rd site)
  have ne : rd site≠31#5 := by cases site <;> decide
  rw [FamilyMemory.updated,ite_eq_right ne,ite_eq_left rfl] at reg
  have d : (dm (doneState s (kind site) (rn site) (rm site) (rd site) (ra site))).regs (rd site)=v := reg
  rw [d]
  cases site with
  | high =>
    change (BitVec.ofInt 64 (highExpr false _ _)).toNat=_
    rw [high_unsigned_word,high_unsigned]
    simp [natural,zr,rn,rm]
  | add =>
    change (BitVec.ofInt 64 (accExpr false _ _ _)).toNat=_
    rw [unsigned_low]
    simp [natural,zr,rn,rm,ra]
  | sub =>
    change (BitVec.ofInt 64 (accExpr true _ _ _)).toNat=_
    rw [unsigned_sub,BitVec.toNat_ofInt]
    simp [natural,zr,rn,rm,ra]

/-- State and arithmetic for every matched execution of each payload word. -/
theorem source_step [VmMeta V] (site : Site) (p : CpuProgram O V) (s : CpuState O V)
    (h : H) (pc : s.pc=address site) (bytes : bytesAt (dm s) (physical site))
    (run : s.status=.Running) (exec : s.mem.canExec s.pc 4=true) :
    ∃ t : NativeFields H, ∃ u : CpuState O V,
      (∀ t', nativeStep (kind site) (rn site) (rm site) (rd site) (ra site) ⟨dm s,h⟩ t' ↔ t'=t) ∧
      (∀ u', Step p s u' ↔ u'=u) ∧ Related t u ∧
      t.arch.pc=address site+4 ∧ t.history=h ∧
      (t.arch.regs (rd site)).toNat=natural site (dm s) ∧
      ((dm u).regs (rd site)).toNat=natural site (dm s) := by
  let post:=doneState s (kind site) (rn site) (rm site) (rd site) (ra site)
  have align : s.pc.toNat%4=0 := pc ▸ (by cases site <;> decide)
  have image : bytesAt (dm s) (word (kind site) (rn site) (rm site) (rd site) (ra site)) := (field_words site) ▸ bytes
  refine ⟨⟨dm post,h⟩,post,fun _ => (and_iff_right align).trans (graph_iff ..),?_,rfl,?_,rfl,destination ..,destination ..⟩
  · intro y
    have st := fullStep p s y (kind site) (rn site) (rm site) (rd site) (ra site) image
    rw [ite_eq_left ⟨align,exec⟩] at st
    exact st.trans (and_iff_right run)
  · change s.pc+4#64=address site+4
    rw [pc]
    rfl

theorem high_zero (s : Arch) : natural .high s=0 ↔ (s.regs 9).toNat*(s.regs 8).toNat<2^64 := by
  exact Nat.div_eq_zero_iff_lt (by decide)

theorem add_minus_one (s : Arch) (mask : (s.regs 10).toNat=2^64-1)
    (nonzero : 0<(s.regs 8).toNat*(s.regs 9).toNat)
    (fits : (s.regs 8).toNat*(s.regs 9).toNat<2^64) :
    natural .add s=(s.regs 8).toNat*(s.regs 9).toNat-1 := by
  unfold natural
  simp only [mask]
  omega

theorem trial_remainder (s : Arch)
    (quotient : (s.regs 13).toNat=(s.regs 11).toNat/(s.regs 12).toNat) :
    natural .sub s=(s.regs 11).toNat%(s.regs 12).toNat := by
  let x:=(s.regs 11).toNat
  let y:=(s.regs 12).toNat
  have mul : (x/y)*y≤x := Nat.div_mul_le_self _ _
  have mod : x % y=x-(x/y)*y := Nat.mod_eq_sub_div_mul
  have lim : x<2^64 := (s.regs 11).isLt
  have rem : x-(x/y)*y<2^64 := by omega
  simp only [natural,quotient]
  change (((x:Int)-(x/y:Nat)*(y:Int))%2^64).toNat=x%y
  rw [←Int.natCast_mul,←Int.natCast_sub mul,mod]
  omega

#print axioms source_step
#print axioms high_zero
#print axioms add_minus_one
#print axioms trial_remainder
end HOLBridge.Multiply.PrimeCover
