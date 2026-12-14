import Mathlib.Tactic.IntervalCases
import StructureAction
import OriginalClosure.MaskCardinality

namespace OriginalClosure.VectorGap
open Arm64 HOLBridge
open HOLBridge.FamilyMemory (rejectMask acceptMask rejectWord)
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

abbrev domain (w : BitVec 32) := w &&& 0x9f20c400#32=0x0e20c400#32

def actual (w : BitVec 32) : Instr :=
  .simdThreeSame (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 22 2) (w.extractLsb' 16 5)
    (w.extractLsb' 11 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)

theorem decode_original {w : BitVec 32} (h : domain w) : Arm64.decode w=some (actual w) := by
  have noMask (m v : BitVec 32) (diff : (0x0e20c400#32 &&& m)≠(v &&& 0x9f20c400#32)) :
      (w &&& m == v)=false := rejectMask w _ _ _ _ h diff
  have noWord (v : BitVec 32) (diff : (v &&& 0x9f20c400#32)≠0x0e20c400#32) : (w==v)=false :=
    rejectWord w _ _ _ h diff
  have selected : (w &&& 0x9f200400#32 == 0x0e200400#32)=true := acceptMask w _ _ _ _ h (by decide) (by decide)
  simp (disch := decide +kernel) only [Arm64.decode,selected,noMask,noWord,
    Bool.or_false,Bool.false_and,Bool.false_eq_true,↓reduceIte,actual]

theorem raw_count : MaskCardinality.cardinality (0x9f20c400#32) (0x0e20c400#32)=4194304 := by
  exact (MaskCardinality.card 32 (0x9f20c400#32) (0x0e20c400#32)).trans (by decide +kernel)

def message (q u : Bool) (size : BitVec 2) (op : BitVec 5) : String :=
  match simdThreeSameFpMnemonic u size op with
  | some mnem =>
    s!"unsupported AdvSIMD: simdThreeSame vector-FP {mnem} (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={op.toNat}) — vector FP not modeled in Arm64/Trusted/ISA"
  | none =>
    s!"unsupported AdvSIMD: simdThreeSame (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={op.toNat}) — architecturally UNDEFINED"

theorem fieldBit (w : BitVec 32) (base len i : Nat) (h : i<len) :
    (w.extractLsb' base len).extractLsb' i 1=w.extractLsb' (base+i) 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain rfl : j=0 := by omega
  simp only [BitVec.getLsbD_extractLsb',Nat.zero_lt_succ,decide_true,Bool.true_and,Nat.add_zero,h]

theorem opcode {w : BitVec 32} (h : domain w) : w.extractLsb' 11 5=3#2 ++ w.extractLsb' 11 3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bits := congrArg (fun x : BitVec 32 => x.getLsbD (11+i)) h
  interval_cases i <;> bv_normalize <;> simp_all [beq_iff_eq] <;> simp (disch := decide) [fieldBit] at * <;> grind

theorem refusal [VmMeta V] (q u : Bool) (sz : BitVec 2) (lo : BitVec 3) (rm rn rd : BitVec 5) (s : CpuState O V) :
    execInstPure (.simdThreeSame q u sz rm (3#2 ++ lo) rn rd) s=
      {s with status:=.Exception (message q u sz (3#2 ++ lo))} := by
  have a := (by decide +kernel : ∀ x : BitVec 2, x=0 ∨ x=1 ∨ x=2 ∨ x=3) sz
  have b := (by decide +kernel : ∀ x : BitVec 3, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7) lo
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases q <;> cases u <;> rfl

def reason (w : BitVec 32) := message (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 22 2) (w.extractLsb' 11 5)

theorem effect [VmMeta V] (s : CpuState O V) {w : BitVec 32} (h : domain w) :
    execInstPure (actual w) s={s with status:=.Exception (reason w)} := by
  simp only [actual,reason,opcode h]
  exact refusal ..

end OriginalClosure.VectorGap
