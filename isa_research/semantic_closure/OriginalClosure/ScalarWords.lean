import OriginalClosure.ScalarDecode
import FreshFP.FFTCore
import FreshFP.Strict

namespace OriginalClosure.Scalar
open FreshFP Float64

def physical (op : BinOp) (w : BitVec 32) : Prop :=
  w.toNat &&& (plan op).1.mask = (plan op).1.value

theorem physical_iff (op : BinOp) (w : BitVec 32) :
    physical op w ↔ w.toNat &&& 0xffe0fc00 = tag op := by simp [physical,plan_eq]

def r (w : BitVec 32) (lo : Nat) : Fin 32 :=
  ⟨fld w.toNat lo 5, Nat.mod_lt _ (by decide)⟩

theorem strict_decode (op : BinOp) (w : BitVec 32) (h : physical op w) :
    Strict.decode w.toNat=some (.bin op (r w 0) (r w 5) (r w 16)) := by
  have hw := (physical_iff op w).mp h
  cases op <;> simp [Strict.decode,hw,tag,r] at *

theorem fft_decode (op : BinOp) (w : BitVec 32) (h : physical op w) (supported : op≠.div) :
    FFTCore.decode w.toNat=some (.bin op (r w 0) (r w 5) (r w 16) false) := by
  have hw := (physical_iff op w).mp h
  cases op <;> simp [FFTCore.decode,hw,tag,r] at *

def group (op : BinOp) : BitVec 6 :=
  match op with | .add => 10 | .sub => 14 | .mul => 2 | .div => 6

def pack (op : BinOp) (d n m : BitVec 5) : BitVec 32 := 0x0f3#11 ++ m ++ group op ++ n ++ d

private def assemble (high : BitVec 11) (m : BitVec 5) (opcode : BitVec 6) (n d : BitVec 5) :=
  high ++ m ++ opcode ++ n ++ d

private theorem mask (a : BitVec 11) (m : BitVec 5) (b : BitVec 6) (n d : BitVec 5) :
    assemble a m b n d &&& 0xffe0fc00#32 = assemble a 0 b 0 0 := by
  rw [show 0xffe0fc00#32=assemble (BitVec.allOnes 11) 0 (BitVec.allOnes 6) 0 0 by decide]
  have z (v : BitVec 5) : v &&& (0 : BitVec 5)=0 := BitVec.and_zero
  simp only [assemble,@BitVec.and_append 27 5,@BitVec.and_append 22 5,
    @BitVec.and_append 16 6,@BitVec.and_append 11 5,z, @BitVec.and_allOnes 11, @BitVec.and_allOnes 6]

private theorem split_word (w : BitVec 32) :
    assemble (w.extractLsb' 21 11) (w.extractLsb' 16 5) (w.extractLsb' 10 6)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5) = w := by
  unfold assemble
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 21=16+5),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16=10+6),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 10=5+5),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 5=0+5)]
  exact BitVec.extractLsb'_eq_self

private theorem base (op : BinOp) : (assemble 0x0f3 0 (group op) 0 0).toNat=tag op := by
  cases op <;> decide

private theorem opcode_inj {a c : BitVec 11} {b d : BitVec 6}
    (h : assemble a 0 b 0 0=assemble c 0 d 0 0) : a=c ∧ b=d := by
  simp only [assemble,BitVec.append_left_inj] at h
  have high := congrArg (fun z : BitVec 22 => z.extractLsb' 6 16) h
  have op := congrArg (fun z : BitVec 22 => z.extractLsb' 0 6) h
  simp only [BitVec.extractLsb'_append_eq_left] at high
  simp only [BitVec.extractLsb'_append_eq_right] at op
  exact ⟨(BitVec.append_left_inj (0#5)).mp high,op⟩

theorem physical_image (op : BinOp) (w : BitVec 32) :
    physical op w ↔ ∃ d n m : BitVec 5, w=pack op d n m := by
  rw [physical_iff,←base]
  change (w &&& 0xffe0fc00#32).toNat = _ ↔ _
  rw [BitVec.toNat_inj]
  constructor
  · intro h
    rw [←split_word w,mask] at h
    obtain ⟨high,code⟩ := opcode_inj h
    refine ⟨w.extractLsb' 0 5,w.extractLsb' 5 5,w.extractLsb' 16 5,?_⟩
    change w=assemble 0x0f3 _ (group op) _ _
    exact (split_word w).symm.trans (by rw [high,code])
  · rintro ⟨d,n,m,rfl⟩
    exact mask _ _ _ _ _

end OriginalClosure.Scalar
