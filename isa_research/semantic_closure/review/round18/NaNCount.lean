import RawOrder
import Mathlib.Data.Finset.Prod

namespace RawAdd
open SemanticFP SemanticFP.UnpackSource
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private theorem fields (w : UInt64) :
    ((unpack w false).cls=.qnan ↔ expField w=2047 ∧ 2^51≤fracField w) ∧
    ((unpack w false).cls=.snan ↔ expField w=2047 ∧ 0<fracField w ∧ fracField w<2^51) := by
  have frac : fracField w<2^52 := Nat.mod_lt _ (by decide)
  have bit : (fracField w).testBit 51=decide (2^51≤fracField w) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  rw [cases64]
  dsimp only
  by_cases z : expField w=0
  · simp [z]; split <;> simp
  by_cases t : expField w=2047
  · by_cases f : fracField w=0
    · simp [z,t,f]
    · by_cases q : 2^51≤fracField w <;> simp [z,t,f,bit,q,Nat.pos_of_ne_zero f]
      all_goals omega
  · simp [z,t]

def nanSet (c : Kind) : Finset UInt64 := Finset.univ.filter fun w => (unpack w false).cls=c

private def band (base span : Nat) : Finset UInt64 :=
  (Finset.range span).image fun n => (base+n).toUInt64

private theorem band_mem (w : UInt64) {base span} (hw : base+span≤2^64) :
    w∈band base span ↔ base≤w.toNat ∧ w.toNat<base+span := by
  simp only [band,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have lt : base+i<2^64 := by omega
    change base≤(UInt64.ofNat _).toNat ∧ _<_
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt lt]
    omega
  · rintro ⟨lo,hi⟩
    refine ⟨w.toNat-base,by omega,?_⟩
    have z : base+(w.toNat-base)=w.toNat := by omega
    rw [z]; simp

private theorem band_card {base span} (hw : base+span≤2^64) : (band base span).card=span := by
  apply Eq.trans ?_ (Finset.card_range span)
  unfold band
  apply Finset.card_image_iff.mpr
  intro i hi j hj eq
  have li := Finset.mem_range.mp hi
  have lj := Finset.mem_range.mp hj
  have e := congrArg UInt64.toNat eq
  change (UInt64.ofNat (base+i)).toNat=(UInt64.ofNat (base+j)).toNat at e
  simp only [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (show base+i<2^64 by omega),
    Nat.mod_eq_of_lt (show base+j<2^64 by omega)] at e
  omega

private def bothSigns (base span : Nat) := band base span ∪ band (2^63+base) span

private theorem both_card {base span} (bound : base+span≤2^63) : (bothSigns base span).card=2*span := by
  have a : base+span≤2^64 := by omega
  have b : 2^63+base+span≤2^64 := by omega
  have disjoint : Disjoint (band base span) (band (2^63+base) span) := by
    apply Finset.disjoint_left.mpr
    intro w lo hi
    have := (band_mem w a).1 lo
    have := (band_mem w b).1 hi
    omega
  rw [bothSigns,Finset.card_union_of_disjoint disjoint,band_card a,band_card b]
  omega

private theorem ranges (w : UInt64) :
    (w∈nanSet .qnan ↔ w∈bothSigns 0x7ff8000000000000 (2^51)) ∧
    (w∈nanSet .snan ↔ w∈bothSigns 0x7ff0000000000001 (2^51-1)) := by
  have limit : w.toNat<2^64 := w.toNat_lt_size
  simp only [nanSet,Finset.mem_filter,Finset.mem_univ,true_and,bothSigns,Finset.mem_union,
    band_mem w (by decide : 0x7ff8000000000000+2^51≤2^64),
    band_mem w (by decide : 2^63+0x7ff8000000000000+2^51≤2^64),
    band_mem w (by decide : 0x7ff0000000000001+(2^51-1)≤2^64),
    band_mem w (by decide : 2^63+0x7ff0000000000001+(2^51-1)≤2^64),
    (fields w).1,(fields w).2,expField,fracField]
  omega

theorem populations : (nanSet .qnan).card=2^52 ∧ (nanSet .snan).card=2^52-2 := by
  have q : nanSet .qnan=bothSigns 0x7ff8000000000000 (2^51) := Finset.ext fun w => (ranges w).1
  have s : nanSet .snan=bothSigns 0x7ff0000000000001 (2^51-1) := Finset.ext fun w => (ranges w).2
  rw [q,s,both_card (by decide),both_card (by decide)]
  decide

def asymmetric (fpsr : Nat) : Finset (UInt64 × UInt64) :=
  Finset.univ.filter fun p => lane p.1 p.2 fpsr≠lane p.2 p.1 fpsr

theorem exact_count (fpsr : Nat) : (asymmetric fpsr).card=40564819207303313826296738349062 := by
  have eq : asymmetric fpsr = (nanSet .qnan).offDiag ∪ (nanSet .snan).offDiag := by
    ext ⟨x,y⟩
    simp only [asymmetric,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_offDiag,nanSet,swap_iff]
    tauto
  have disjoint : Disjoint (nanSet .qnan).offDiag (nanSet .snan).offDiag := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ a b
    simp only [Finset.mem_offDiag,nanSet,Finset.mem_filter,Finset.mem_univ,true_and] at a b
    exact Kind.noConfusion (a.1.symm.trans b.1)
  rw [eq,Finset.card_union_of_disjoint disjoint,Finset.offDiag_card,Finset.offDiag_card,populations.1,populations.2]
  decide

end RawAdd
