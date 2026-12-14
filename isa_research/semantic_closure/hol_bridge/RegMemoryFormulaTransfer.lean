import RegMemoryFormulaTerms
import MemoryFormulaTransfer
import MultiplyFormulaTransfer

namespace HOLBridge.Physical.RegMemory
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.Ports
open HOLBridge.Physical.MemSite (pack unpack unpack_eq)
open HOLBridge.FamilyMemory (rowWord bytesAt ready zr updated)
open HOLBridge.RegisterOffset (address offset width)
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000

def scale (k : Bool) : BitVec 1 := if k then 1 else 0

def original : Bool → Bool → Bool → Expr [] P
  | false, false, false => wstr0
  | false, false, true => wstr2
  | false, true, false => wldr0
  | false, true, true => wldr2
  | true, false, false => xstr0
  | true, false, true => xstr3
  | true, true, false => xldr0
  | true, true, true => xldr3

def guard : Bool → Bool → Bool → Expr [] (I ⇒ₚ I ⇒ₚ I ⇒ₚ St ⇒ₚ St ⇒ₚ P)
  | false, false, false => wstr0Guard
  | false, false, true => wstr2Guard
  | false, true, false => wldr0Guard
  | false, true, true => wldr2Guard
  | true, false, false => xstr0Guard
  | true, false, true => xstr3Guard
  | true, true, false => xldr0Guard
  | true, true, true => xldr3Guard

def outcome : Bool → Bool → Bool → Expr [] (I ⇒ₚ I ⇒ₚ I ⇒ₚ St ⇒ₚ St ⇒ₚ P)
  | false, false, false => wstr0Outcome
  | false, false, true => wstr2Outcome
  | false, true, false => wldr0Outcome
  | false, true, true => wldr2Outcome
  | true, false, false => xstr0Outcome
  | true, false, true => xstr3Outcome
  | true, true, false => xldr0Outcome
  | true, true, true => xldr3Outcome

def sourceStep (w b k : Bool) (n m d : BitVec 5) (s t : State) :=
  interpret (outcome w b k) (fun _ _ => False) n m d s t

def numeral (w b k : Bool) (n m d : BitVec 5) : Nat :=
  let base := if w then (if b then (if k then 4167071744 else 4167067648) else
                                      (if k then 4162877440 else 4162873344)) else
                        (if b then (if k then 3093329920 else 3093325824) else
                                      (if k then 3089135616 else 3089131520))
  base+(m.toNat*65536+(n.toNat*32+d.toNat))

private theorem cat (x : BitVec j) (y : BitVec k) : (x++y).toNat=x.toNat*2^k+y.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]

theorem raw_numeric (w b k : Bool) (n m d : BitVec 5) : numeral w b k n m d=(rowWord w b n m d (scale k)).toNat := by
  cases w <;> cases b <;> cases k <;> simp [numeral,rowWord,FamilyMemory.word,FamilyMemory.w32Word,scale,cat] <;> omega

theorem guard_iff (w b k : Bool) (R : State → State → Prop) (n m d : BitVec 5) (s t : State) :
    interpret (guard w b k) R n m d s t ↔ bytesAt s.arch (rowWord w b n m d (scale k)) := by
  have form : interpret (guard w b k) R n m d s t ↔
      MulFamily.byteGuard s.arch (BitVec.ofNat 32 (numeral w b k n m d)) := by
    cases w <;> cases b <;> cases k <;> rfl
  rw [form,raw_numeric,BitVec.ofNat_toNat,BitVec.setWidth_eq,MulFamily.byteGuard_iff]

abbrev ByteMap := BitVec 64 → BitVec 8
abbrev Lanes8 := BitVec 64 → BitVec 3 → BitVec 8
abbrev Lanes4 := BitVec 32 → BitVec 2 → BitVec 8
private def dataPort (l8 : Lanes8) (l4 : Lanes4) (wide b : Bool) (s : State) (d : BitVec 5)
    (a v : BitVec 64) (z : ByteMap) : Prop :=
  if wide then
    let block := bus.eval (Env.nil (φ := busTypes)) (laneAddress a) (l8 v) s.arch.bytes
    if b then block s.arch.bytes ∧ z=s.arch.bytes else block z ∧ v=zr s.arch d
  else
    let block := bus.eval (Env.nil (φ := Word32Bus.busTypes)) (Word32Bus.laneAddress a) (l4 (v.truncate 32)) s.arch.bytes
    if b then block s.arch.bytes ∧ z=s.arch.bytes else block z ∧ v.truncate 32=(zr s.arch d).truncate 32

def event (wide b : Bool) (a : BitVec 64) : EventPorts.Payload :=
  EventPorts.fromMem (.inl (RegisterOffset.access wide b a))
private def resultState (wide b : Bool) (s : State) (d : BitVec 5) (a p v : BitVec 64) (z : ByteMap) : State :=
  ⟨⟨p,if b then updated s.arch.regs d v else s.arch.regs,s.arch.vectors,s.arch.flags,z⟩,event wide b a::s.history⟩
private def transfer (l8 : Lanes8) (l4 : Lanes4) (wide b k : Bool) (n m d : BitVec 5) (s t : State)
    (a p v : BitVec 64) (z : ByteMap) := move.eval (Env.nil (φ := sourceMoveTypes))
    (addGraph (s.arch.regs n) (offset wide k s.arch m)) (addGraph s.arch.pc 4)
    (dataPort l8 l4 wide b s d) (resultState wide b s d) t a p v z
private def normal (l8 : Lanes8) (l4 : Lanes4) (wide b k : Bool) (n m d : BitVec 5) (s t : State) :=
  let permits := transfer l8 l4 wide b k n m d s t
  if wide then ∃ a p v z, permits a p v z else ∃ a p (v : BitVec 32) z, permits a p (v.zeroExtend 64) z

private theorem exact_wires (w b k : Bool) (R : State → State → Prop) (n m d : BitVec 5) (s t : State) :
    interpret (outcome w b k) R n m d s t ↔ s.arch.pc.toNat%4=0 ∧
      (ready s.arch n → normal laneValue Word32Bus.laneValue w b k n m d s t) := by
  let l8 := fun (v : BitVec 64) (i : BitVec 3) => BitVec.ofNat 8 ((v.toNat / 2^(8*i.toNat)) % 2^8)
  let l4 := fun (v : BitVec 32) (i : BitVec 2) => BitVec.ofNat 8 ((v.toNat / 2^(8*i.toNat)) % 2^8)
  have same8 : l8=laneValue := by funext v i; apply BitVec.eq_of_toNat_eq; simp [l8,laneValue,Nat.shiftRight_eq_div_pow]
  have same4 : l4=Word32Bus.laneValue := by funext v i; apply BitVec.eq_of_toNat_eq; simp [l4,Word32Bus.laneValue,Nat.shiftRight_eq_div_pow]
  rw [←same8,←same4]
  cases w <;> cases b <;> cases k <;> rfl

private def previousResult (w b : Bool) (s : State) (d : BitVec 5) :=
  if w then FamilyMemory.assembled (unpack s) b d else RegisterOffset.assemble32 (unpack s) b d
private def previousData (w b : Bool) (s : State) (d : BitVec 5) :=
  if w then FamilyMemory.transfer b (unpack s) d else RegisterOffset.transfer32 b (unpack s) d

private theorem result_pack (w b : Bool) (s : State) (d : BitVec 5) (a p v : BitVec 64) (z : ByteMap) :
    resultState w b s d a p v z=pack (previousResult w b s d a p v z) := by
  cases w <;> cases b <;> simp [previousResult,resultState,pack,unpack,FamilyMemory.assembled,RegisterOffset.assemble32,
    event,RegisterOffset.access,SiteMemory.access,List.map_map,Function.comp_def,EventPorts.mem_right]

private theorem transfer_iff (w b k : Bool) (n m d : BitVec 5) (s t : State) (a p v : BitVec 64) (z : ByteMap) :
    transfer laneValue Word32Bus.laneValue w b k n m d s t a p v z ↔
    move.eval (Env.nil (φ := SiteMemory.portTypes EventPorts.MemOther))
    (addGraph (s.arch.regs n) (offset w k s.arch m)) (addGraph s.arch.pc 4)
    (previousData w b s d) (previousResult w b s d) (unpack t) a p v z := by
  refine (Logic.move_iff sourceMoveTypes _ _ _ _ t a p v z).trans (Iff.trans ?_
    (Logic.move_iff (SiteMemory.portTypes EventPorts.MemOther) _ _ _ _ (unpack t) a p v z).symm)
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  refine and_congr ?_ ?_
  · cases w <;> cases b <;> rfl
  · exact (congrArg (t=·) (result_pack w b s d a p v z)).to_iff.trans (unpack_eq t _).symm

private theorem normal_iff (w b k : Bool) (n m d : BitVec 5) (s t : State) :
    normal laneValue Word32Bus.laneValue w b k n m d s t ↔ RegisterOffset.normal w b n m d k (unpack s) (unpack t) := by
  cases w
  · refine exists_congr fun a => exists_congr fun p => exists_congr fun v => exists_congr fun z => ?_
    exact transfer_iff false b k n m d s t a p (v.zeroExtend 64) z
  · refine exists_congr fun a => exists_congr fun p => exists_congr fun v => exists_congr fun z => ?_
    cases k <;> exact transfer_iff true b _ n m d s t a p v z

theorem outcome_iff (w b k : Bool) (R : State → State → Prop) (n m d : BitVec 5) (s t : State) :
    interpret (outcome w b k) R n m d s t ↔ RegisterOffset.nativeStep w b n m d k (unpack s) (unpack t) := by
  rw [exact_wires,normal_iff]
  rfl

theorem exact_original (w b k : Bool) (R : State → State → Prop) : interpret (original w b k) R ↔
    ∀ n m d s t, bytesAt s.arch (rowWord w b n m d (scale k)) → (R s t ↔ sourceStep w b k n m d s t) := by
  have shape : interpret (original w b k) R ↔ ∀ n m d s t, interpret (guard w b k) R n m d s t →
      (R s t ↔ interpret (outcome w b k) R n m d s t) := by
    cases w <;> cases b <;> cases k
    · exact wstr0_structure R
    · exact wstr2_structure R
    · exact wldr0_structure R
    · exact wldr2_structure R
    · exact xstr0_structure R
    · exact xstr3_structure R
    · exact xldr0_structure R
    · exact xldr3_structure R
  refine shape.trans ⟨fun h n m d s t bytes => ?_,fun h n m d s t bytes => ?_⟩
  · exact (h n m d s t ((guard_iff ..).mpr bytes)).trans ((outcome_iff ..).trans (outcome_iff ..).symm)
  · exact (h n m d s t ((guard_iff ..).mp bytes)).trans ((outcome_iff ..).trans (outcome_iff ..).symm)

#print axioms guard_iff
#print axioms exact_original
end HOLBridge.Physical.RegMemory
