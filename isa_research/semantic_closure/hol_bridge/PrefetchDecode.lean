import MemoryOutsideDecode

namespace HOLBridge.Prefetch
open Arm64 HOLBridge.StatePorts
open HOLBridge.FamilyMemory (acceptMask rejectMask rejectWord)

def value (reg : Bool) : BitVec 32 := if reg then 0xf8a00800 else 0xf8800000
abbrev selected (reg : Bool) (r : BitVec 32) := r &&& 0xffe00c00#32=value reg

def mode (reg : Bool) (r : BitVec 32) : AddrMode :=
  let rn := Reg.fromSPBits (r.extractLsb' 5 5)
  if reg then .RegOffset rn (Reg.fromZRBits (r.extractLsb' 16 5))
    (ExtendType.ofBits (r.extractLsb' 13 3)) (if r.getLsbD 12 then 3 else 0)
  else .UnscaledOffset rn ((r.extractLsb' 12 9).signExtend 64)

def valid (reg : Bool) (r : BitVec 32) := !reg || (r.extractLsb' 13 3).getLsbD 1
def op (reg : Bool) (r : BitVec 32) : Option Instr :=
  if valid reg r then some (.prfm (r.extractLsb' 0 5) (mode reg r)) else none

abbrev high (reg : Bool) : BitVec 11 := if reg then 0x7c5 else 0x7c4
abbrev tag (reg : Bool) : BitVec 2 := if reg then 2 else 0
def word (reg : Bool) (i : BitVec 9) (n d : BitVec 5) : BitVec 32 :=
  high reg ++ i ++ tag reg ++ n ++ d

private theorem app_iff {a c : BitVec p} {b d : BitVec q} : a++b=c++d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' q p) h,
      by simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 q) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem complete (reg : Bool) (r : BitVec 32) : selected reg r ↔
    r=word reg (r.extractLsb' 12 9) (r.extractLsb' 5 5) (r.extractLsb' 0 5) := by
  let x := r.extractLsb' 21 11
  let y := r.extractLsb' 12 9
  let z := r.extractLsb' 10 2
  let n := r.extractLsb' 5 5
  let d := r.extractLsb' 0 5
  have rep : r=x++y++z++n++d := by dsimp [x,y,z,n,d]; bv_normalize
  have v : value reg=high reg ++ 0#9 ++ tag reg ++ 0#5 ++ 0#5 := by cases reg <;> rfl
  change r &&& (2047#11 ++ 0#9 ++ 3#2 ++ 0#5 ++ 0#5)=value reg ↔ r=high reg++y++tag reg++n++d
  rw [v,rep]
  have ox : x &&& 2047#11=x := BitVec.and_allOnes
  have oz : z &&& 3#2=z := BitVec.and_allOnes
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 20 2,
    @BitVec.and_append 11 9,BitVec.and_zero,ox,oz,@app_iff 27 5,@app_iff 22 5,@app_iff 20 2,@app_iff 11 9,eq_self,and_true]

theorem fields (reg : Bool) (i : BitVec 9) (n d : BitVec 5) :
    (word reg i n d).extractLsb' 12 9=i ∧ (word reg i n d).extractLsb' 5 5=n ∧
    (word reg i n d).extractLsb' 0 5=d ∧ valid reg (word reg i n d)=(!reg || i.getLsbD 2) := by
  refine ⟨by cases reg <;> simp only [word,high,tag,↓reduceIte] <;> bv_normalize,
    by cases reg <;> simp only [word,high,tag,↓reduceIte] <;> bv_normalize,
    by cases reg <;> simp only [word,high,tag,↓reduceIte] <;> bv_normalize,?_⟩
  simp +decide only [valid,word,BitVec.getLsbD_extractLsb',@BitVec.getLsbD_append 27 5,@BitVec.getLsbD_append 22 5,
    @BitVec.getLsbD_append 20 2,@BitVec.getLsbD_append 11 9,Nat.reduceAdd,Nat.reduceSub,
    Bool.true_and,decide_true,↓reduceIte]

theorem counts : 2^9*2^5*2^5=524288 ∧
    (List.range 512).countP (fun n => (BitVec.ofNat 9 n).getLsbD 2) * 2^5 * 2^5=262144 ∧
    (List.range 512).countP (fun n => !(BitVec.ofNat 9 n).getLsbD 2) * 2^5 * 2^5=262144 := by
  set_option maxRecDepth 4000 in decide +kernel

theorem decode_word (reg : Bool) (r : BitVec 32) (raw : selected reg r) : decode r=op reg r := by
  have common : r &&& 0xffc00000#32=0xf8800000#32 := by
    cases reg
    · exact beq_iff_eq.mp (acceptMask _ _ _ _ _ raw (by decide) (by decide))
    · exact beq_iff_eq.mp (acceptMask _ _ _ _ _ raw (by decide) (by decide))
  have g251 : (r == 0xd503201f#32) = false := rejectWord _ _ _ _ common (by decide)
  have g255 : ((r &&& 0xffe0001f#32) == 0xd4000001#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g257 : ((r &&& 0xffe0001f#32) == 0xd4200000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g261 : ((r &&& 0xfffff01f#32) == 0xd503201f#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g267 : ((r &&& 0xffff0000#32) == 0x00000000#32 && r != 0#32) = false := by
    rw [rejectMask _ _ _ _ _ common (by decide)]
    rfl
  have g271 : ((r &&& 0xffffffe0#32) == 0xd50b7420#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g275 : ((r &&& 0x1f000000#32) == 0x10000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g287 : ((r &&& 0x1f800000#32) == 0x11000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g297 : ((r &&& 0x1f800000#32) == 0x12000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g315 : ((r &&& 0x1f800000#32) == 0x12800000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g331 : ((r &&& 0x1f800000#32) == 0x13000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g350 : ((r &&& 0x7f800000#32) == 0x13800000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g363 : ((r &&& 0x7c000000#32) == 0x14000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g373 : ((r &&& 0x7e000000#32) == 0x34000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g381 : ((r &&& 0x7e000000#32) == 0x36000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g393 : ((r &&& 0xff000010#32) == 0x54000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g400 : ((r &&& 0xff9ffc1f#32) == 0xd61f0000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g410 : ((r &&& 0x1f000000#32) == 0x0a000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g424 : ((r &&& 0x1f200000#32) == 0x0b000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g441 : ((r &&& 0x1fe00000#32) == 0x0b200000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g456 : ((r &&& 0x1fe0fc00#32) == 0x1a000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g465 : ((r &&& 0x3fe00410#32) == 0x3a400000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g478 : ((r &&& 0x3fe00800#32) == 0x1a800000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g488 : ((r &&& 0x7fff0000#32) == 0x5ac00000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g507 : ((r &&& 0x7fe0e000#32) == 0x1ac04000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g517 : ((r &&& 0x7fe00000#32) == 0x1ac00000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g533 : ((r &&& 0x7f000000#32) == 0x1b000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g554 : ((r &&& 0x7f800000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g573 : ((r &&& 0x3e000000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have g613 : ((r &&& 0xffc00000#32) == 0xf9800000#32) = false := rejectMask _ _ _ _ _ common (by decide)
  have unscaled : (r &&& 0xffe00c00#32 == 0xf8800000#32)= !reg := by rw [raw]; cases reg <;> decide
  have index : (r &&& 0xffe00c00#32 == 0xf8a00800#32)=reg := by rw [raw]; cases reg <;> decide
  simp only [decode,g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381, g393, g400, g410, g424, g441, g456, g465, g478, g488, g507, g517, g533, g554, g573, g613,unscaled,index,Bool.false_eq_true,↓reduceIte]
  cases reg <;> cases bit : (r.extractLsb' 13 3).getLsbD 1 <;> simp only [op,valid,mode,bit] <;> rfl

#print axioms complete
#print axioms fields
#print axioms counts
#print axioms decode_word
end HOLBridge.Prefetch
