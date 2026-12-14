import OriginalClosure.ImmediateApplication
import OriginalClosure.VectorInventory

namespace OriginalClosure.ImmediateFloat
open FreshFP SemanticFP

/-- Sign, four fraction bits and three exponent bits select the short floating
    literals. The exponent bit above the low pair distinguishes the two intervals. -/
def immediateOf (x : UInt64) : Nat :=
  let exponent := (x.toNat/2^52)%2048
  128*(x.toNat/2^63) + (if exponent<1024 then 64 else 0) +
    16*(exponent%4) + (x.toNat/2^48)%16

private theorem recover_all : ∀ i : Fin 256, immediateOf (Strict.expandImm i.val)=i.val := by decide +kernel

theorem unique (a b : BitVec 8) (eq : expanded a 64=expanded b 64) : a=b := by
  have same := congrArg (Option.map Nat.toUInt64) eq
  rw [all_double,all_double] at same
  have e := congrArg immediateOf (Option.some.inj same)
  exact BitVec.eq_of_toNat_eq ((recover_all a.toFin).symm.trans (e.trans (recover_all b.toFin)))

def value (i : Fin 256) : ℚ :=
  let s : ℚ := if i.val<128 then 1 else -1
  let exponent : ℤ := (if (i.val/64)%2=0 then 1 else -3) + ((i.val/16)%4:Nat)
  s * ((16+i.val%16:Nat):ℚ)/16 * (2:ℚ)^exponent

set_option maxRecDepth 131072
set_option maxHeartbeats 10000000
private theorem decoded : ∀ i : Fin 256,
    (Arm.unpack64 (Strict.expandImm i.val)).map Arm.Value.real=some (value i) := by decide +kernel

theorem exact_value (i : BitVec 8) :
    ((expanded i 64).bind fun w => Arm.unpack64 w.toUInt64).map Arm.Value.real=some (value i.toFin) := by
  have raw := all_double i
  cases w : expanded i 64 with
  | none => simp [w] at raw
  | some a =>
    have bits : a.toUInt64=Strict.expandImm i.toNat := by simpa [w] using raw
    simpa [bits] using decoded i.toFin

def selected (im : Image) := ((RoundThirteen.wordStream im.text.toList).zipIdx).filterMap
  fun p => if p.1 &&& 0xff201fe0#32 == 0x1e201000#32 then some p.2 else none

theorem sites : selected strictNu=[1,7,8,10,11,12,16,17,22,43,44,45,46,47,52,56,58,75,78,79,80,86,94,95,98,
    99,102,107,115,116,121,123,124,125,126,127,129,137,138,143,145,146,147,148,149,151,159,160] ∧
    selected fftProgram=[] ∧ selected fftw=[] ∧ selected scalarProgram=[] ∧ selected nu=[] := by decide +kernel

private theorem no_other_precision :
    (RoundThirteen.wordStream strictNu.text.toList).all (fun w =>
      !(w &&& 0xff201fe0#32 == 0x1e201000#32) || accepts w)=true := by decide +kernel

theorem physical_double {i w} (read : Scalar.wordAt strictNu i=some w)
    (mask_ok : w &&& 0xff201fe0#32=0x1e201000#32) : ∃ imm d, w=pack imm d := by
  have loaded := (RoundThirteen.physical_word strictNu i).trans read
  have allowed := List.all_eq_true.mp no_other_precision _ (List.mem_of_getElem? loaded)
  have eq : accepts w=true := by simpa [mask_ok] using allowed
  exact ⟨_,_,(members w).mp (beq_iff_eq.mp eq)⟩

end OriginalClosure.ImmediateFloat
