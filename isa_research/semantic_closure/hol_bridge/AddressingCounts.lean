import AddressingOutside

namespace HOLBridge.Physical.Addressing
open Arm64 HOLBridge.StatePorts
set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

/-- The 11 free selector bits are size, opcode, register-index flag,
    option, scale and addressing tag. Three independent physical register
    fields complete each raw word, including words where one field is imm9. -/
def key (r : BitVec 32) := r.extractLsb' 30 2 ++ r.extractLsb' 21 3 ++ r.extractLsb' 10 6
def image (v : BitVec 11) (n m d : BitVec 5) : BitVec 32 :=
  v.extractLsb' 9 2 ++ 0x38#6 ++ v.extractLsb' 6 3 ++ m ++ v.extractLsb' 0 6 ++ n ++ d

theorem fields (v : BitVec 11) (n m d : BitVec 5) :
    key (image v n m d)=v ∧ (image v n m d).extractLsb' 5 5=n ∧
    (image v n m d).extractLsb' 16 5=m ∧ (image v n m d).extractLsb' 0 5=d := by
  unfold key image
  bv_normalize

theorem complete (r : BitVec 32) : broad r ↔
    r=image (key r) (r.extractLsb' 5 5) (r.extractLsb' 16 5) (r.extractLsb' 0 5) := by
  let a := r.extractLsb' 30 2
  let sel := r.extractLsb' 24 6
  let b := r.extractLsb' 21 3
  let m := r.extractLsb' 16 5
  let c := r.extractLsb' 10 6
  let n := r.extractLsb' 5 5
  let d := r.extractLsb' 0 5
  have rep : r=a++sel++b++m++c++n++d := by dsimp [a,sel,b,m,c,n,d]; bv_normalize
  have proj (a : BitVec 2) (s : BitVec 6) (b : BitVec 3) (m : BitVec 5) (c : BitVec 6) (n d : BitVec 5) :
      (a++s++b++m++c++n++d).extractLsb' 24 6=s := by bv_normalize
  have code (a : BitVec 2) (s : BitVec 6) (b : BitVec 3) (m : BitVec 5) (c : BitVec 6) (n d : BitVec 5) :
      let w := a++s++b++m++c++n++d
      image (key w) (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 0 5)=a++56#6++b++m++c++n++d := by
    unfold image key
    bv_normalize
  rw [rep,code]
  change ((a++sel++b++m++c++n++d) &&& (0#2 ++ 63#6 ++ 0#3 ++ 0#5 ++ 0#6 ++ 0#5 ++ 0#5))=
      0#2++56#6++0#3++0#5++0#6++0#5++0#5 ↔ _
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 16 6,@BitVec.and_append 11 5,
    @BitVec.and_append 8 3,@BitVec.and_append 2 6,BitVec.and_zero]
  constructor
  · intro e
    have part := congrArg (BitVec.extractLsb' 24 6) e
    simp only [proj] at part
    have hs : sel=56#6 := (by decide +kernel : ∀ z : BitVec 6, z &&& 63#6=56#6 → z=56#6) sel part
    rw [hs]
  · intro e
    have part := congrArg (BitVec.extractLsb' 24 6) e
    simp only [proj] at part
    rw [part]
    rfl

def effectiveBit (r : BitVec 32) := (r &&& 0x3f000000#32 == 0x38000000#32) &&
    (r &&& 0x3f200c00#32 != 0x38200000#32) && (r &&& 0xffe00c00#32 != 0xf8800000#32) &&
    (r &&& 0xffe00c00#32 != 0xf8a00800#32)

theorem effective_bit (r : BitVec 32) : effectiveBit r=true ↔ effective r := by
  simp [effectiveBit,effective,broad,area,hintI,hintR,and_assoc]

private theorem sameMask (v : BitVec 11) (n m d n' m' d' : BitVec 5) (mask tag : BitVec 32)
    (h : mask &&& 0xffe0fc00#32=mask) :
    (image v n m d &&& mask=tag) ↔ image v n' m' d' &&& mask=tag := by
  have eqn : image v n m d &&& 0xffe0fc00#32=image v n' m' d' &&& 0xffe0fc00#32 := by
    unfold image
    change (_ &&& (3#2 ++ 63#6 ++ 7#3 ++ 0#5 ++ 63#6 ++ 0#5 ++ 0#5))=
      (_ &&& (3#2 ++ 63#6 ++ 7#3 ++ 0#5 ++ 63#6 ++ 0#5 ++ 0#5))
    simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 16 6,@BitVec.and_append 11 5,
      @BitVec.and_append 8 3,@BitVec.and_append 2 6,BitVec.and_zero]

  have masked := congrArg (fun x => x &&& mask) eqn
  simp only [BitVec.and_assoc,BitVec.and_comm 0xffe0fc00#32 mask,h] at masked
  rw [masked]

theorem independent (v : BitVec 11) (n m d n' m' d' : BitVec 5) :
    (effective (image v n m d) ↔ effective (image v n' m' d')) ∧
    unsupported (image v n m d)=unsupported (image v n' m' d') := by
  let r := image v n m d
  let t := image v n' m' d'
  have eqM (mask tag : BitVec 32) (h : mask &&& 0xffe0fc00#32=mask) := sameMask v n m d n' m' d' mask tag h
  have whereAt : locate r=locate t := by unfold locate r t image; congr 1 <;> bv_normalize
  have what : RegisterPartition.rawSlot r=RegisterPartition.rawSlot t := by
    unfold RegisterPartition.rawSlot Unscaled.kind r t image
    congr 1
    · congr 1 <;> bv_normalize
    all_goals bv_normalize
  refine ⟨?_,?_⟩
  · unfold effective broad area hintI hintR
    exact and_congr (eqM _ _ (by decide)) (and_congr (not_congr (eqM _ _ (by decide)))
      (and_congr (not_congr (eqM _ _ (by decide))) (not_congr (eqM _ _ (by decide)))))
  · change unsupported r=unsupported t
    unfold unsupported
    rw [whereAt]
    cases locate t
    · exact decide_eq_decide.mpr (eqM _ _ (by decide))
    · exact decide_eq_decide.mpr (eqM _ _ (by decide))
    · simp only [missing,what]
    all_goals rfl

def count (p : BitVec 32 → Bool) := ((List.range 2048).countP fun j => p (image (BitVec.ofNat 11 j) 0 0 0))*2^15

theorem census : count (fun _ => true)=67108864 ∧ count effectiveBit=57671680 ∧
    count (fun r => effectiveBit r && unsupported r)=37027840 ∧
    count (fun r => effectiveBit r && !unsupported r)=20643840 ∧
    count (fun r => effectiveBit r && decide (locate r=.writeback) && unsupported r)=4194304 ∧
    count (fun r => effectiveBit r && decide (locate r=.unscaled) && unsupported r)=1572864 ∧
    count (fun r => effectiveBit r && decide (locate r=.reg) && unsupported r)=6094848 ∧
    count (fun r => effectiveBit r && decide (locate r=.reservedImm))=8388608 ∧
    count (fun r => effectiveBit r && decide (locate r=.reservedReg))=16777216 := by decide +kernel

#print axioms fields
#print axioms complete
#print axioms effective_bit
#print axioms independent
#print axioms census
end HOLBridge.Physical.Addressing
