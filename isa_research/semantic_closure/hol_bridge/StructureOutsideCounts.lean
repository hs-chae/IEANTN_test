import StructureOutsideComparison

namespace HOLBridge.Physical.StructureOutside
open Arm64 HOLBridge.StatePorts
open HOLBridge.StructureMemory (bare post domain)
set_option maxHeartbeats 4000000
set_option maxRecDepth 64000

def word (wb q ld : Bool) (op : BitVec 4) (sz : BitVec 2) (n m d : BitVec 5) : BitVec 32 :=
  0#1 ++ BitVec.ofBool q ++ 12#6 ++ BitVec.ofBool wb ++ BitVec.ofBool ld ++ 0#1 ++ m ++ op ++ sz ++ n ++ d

theorem fields (wb q ld : Bool) (op : BitVec 4) (sz : BitVec 2) (n m d : BitVec 5) :
    let w := word wb q ld op sz n m d
    w.getLsbD 23=wb ∧ w.getLsbD 30=q ∧ w.getLsbD 22=ld ∧ w.extractLsb' 12 4=op ∧
    w.extractLsb' 10 2=sz ∧ w.extractLsb' 5 5=n ∧ w.extractLsb' 16 5=m ∧ w.extractLsb' 0 5=d := by
  cases wb <;> cases q <;> cases ld <;> unfold word <;> bv_normalize

theorem fixed (wb q ld : Bool) (op : BitVec 4) (sz : BitVec 2) (n m d : BitVec 5) :
    domain (word wb q ld op sz n m d) ↔ wb=true ∨ m=0#5 := by
  have get (a : BitVec 16) (b : BitVec 4) (c : BitVec 2) (n d : BitVec 5) : (a++b++c++n++d).extractLsb' 16 16=a := by bv_normalize
  have part (j : BitVec 16) (b : BitVec 4) (c : BitVec 2) (n d : BitVec 5) (mask val : BitVec 16) :
      (j++b++c++n++d) &&& (mask++0#4++0#2++0#5++0#5)=val++0#4++0#2++0#5++0#5 ↔ j &&& mask=val := by
    simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 20 2,@BitVec.and_append 16 4,BitVec.and_zero]
    constructor
    · intro h
      simpa only [get] using congrArg (BitVec.extractLsb' 16 16) h
    · intro h
      rw [h]
  let j := 0#1 ++ BitVec.ofBool q ++ 12#6 ++ BitVec.ofBool wb ++ BitVec.ofBool ld ++ 0#1 ++ m
  have finite : ∀ (wb q ld : Bool) (m : BitVec 5),
      let t := 0#1 ++ BitVec.ofBool q ++ 12#6 ++ BitVec.ofBool wb ++ BitVec.ofBool ld ++ 0#1 ++ m
      (t &&& 0xbfbf#16=0x0c00#16 ∨ t &&& 0xbfa0#16=0x0c80#16) ↔ wb=true ∨ m=0#5 := by decide +kernel
  exact (or_congr (part j op sz n d 0xbfbf 0x0c00) (part j op sz n d 0xbfa0 0x0c80)).trans (finite wb q ld m)

theorem complete (r : BitVec 32) (h : domain r) :
    let wb := r.getLsbD 23
    let m := r.extractLsb' 16 5
    (wb=true ∨ m=0#5) ∧ r=word wb (r.getLsbD 30) (r.getLsbD 22) (r.extractLsb' 12 4)
        (r.extractLsb' 10 2) (r.extractLsb' 5 5) m (r.extractLsb' 0 5) := by
  let fixedBits := 0xbf200000#32
  have common : r &&& fixedBits=0x0c000000#32 := by
    rcases h with a|b
    · exact beq_iff_eq.mp (FamilyMemory.acceptMask _ _ _ _ _ a (by decide) (by decide))
    · exact beq_iff_eq.mp (FamilyMemory.acceptMask _ _ _ _ _ b (by decide) (by decide))
  have upper : r.getLsbD 31=false := by
    simpa [fixedBits,BitVec.getLsbD_and] using congrArg (fun a : BitVec 32 => a.getLsbD 31) common
  have lower : r.getLsbD 21=false := by
    simpa [fixedBits,BitVec.getLsbD_and] using congrArg (fun a : BitVec 32 => a.getLsbD 21) common
  have mid (a : BitVec 2) (b : BitVec 6) (c : BitVec 24) : (a++b++c).extractLsb' 24 6=b := by bv_normalize
  have cut : r=r.extractLsb' 30 2 ++ r.extractLsb' 24 6 ++ r.extractLsb' 0 24 := by bv_normalize
  have mh := congrArg (BitVec.extractLsb' 24 6) common
  rw [cut] at mh
  change (((r.extractLsb' 30 2 ++ r.extractLsb' 24 6 ++ r.extractLsb' 0 24) &&& (2#2++63#6++0x200000#24)).extractLsb' 24 6)=12#6 at mh
  simp only [@BitVec.and_append 8 24,@BitVec.and_append 2 6,mid] at mh
  have middle : r.extractLsb' 24 6=12#6 :=
    (by decide +kernel : ∀ x : BitVec 6, x &&& 63#6=12#6 → x=12#6) _ mh
  have rep : r=BitVec.ofBool (r.getLsbD 31) ++ BitVec.ofBool (r.getLsbD 30) ++ r.extractLsb' 24 6 ++
      BitVec.ofBool (r.getLsbD 23) ++ BitVec.ofBool (r.getLsbD 22) ++ BitVec.ofBool (r.getLsbD 21) ++
      r.extractLsb' 16 5 ++ r.extractLsb' 12 4 ++ r.extractLsb' 10 2 ++ r.extractLsb' 5 5 ++ r.extractLsb' 0 5 := by
    bv_normalize
  rw [upper,lower,middle] at rep
  exact ⟨(fixed ..).mp (rep ▸ h),rep⟩

private theorem mask_free (g : Gap) (wb q ld : Bool) (op : BitVec 4) (sz : BitVec 2) (n m d : BitVec 5) :
    cube g (word wb q ld op sz n m d) ↔ cube g (word wb q false op 0 0 m 0) := by
  have keep : 0xffbff000#32 &&& (certificate g).mask=(certificate g).mask := by cases g <;> decide +kernel
  have all (b : Bool) (z : BitVec 2) (x y : BitVec 5) :
      word wb q b op z x m y &&& 0xffbff000#32=word wb q false op 0 0 m 0 := by
    unfold word
    change (_ &&& (1#1++1#1++63#6++1#1++0#1++1#1++31#5++15#4++0#2++0#5++0#5))=_
    simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 20 2,@BitVec.and_append 16 4,
      @BitVec.and_append 11 5,@BitVec.and_append 10 1,@BitVec.and_append 9 1,@BitVec.and_append 8 1,
      @BitVec.and_append 2 6,@BitVec.and_append 1 1,BitVec.and_zero]
    cases wb <;> cases q <;> bv_normalize
  have eqn := congrArg (fun w => w &&& (certificate g).mask) (all ld sz n d)
  simp only [BitVec.and_assoc,keep] at eqn
  unfold cube
  rw [eqn]

theorem independent (wb q ld : Bool) (op : BitVec 4) (sz : BitVec 2) (n m d : BitVec 5) :
    outside (word wb q ld op sz n m d)=outside (word wb q false op 0 0 m 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [covered,covered]
  exact exists_congr fun g => mask_free g wb q ld op sz n m d

def acceptedSelector (wb q : Bool) (op : BitVec 4) (m : BitVec 5) : Bool :=
  op==7 || op==6 || op==2 || (op==10 && q) || (op==4 && wb) || (op==8 && (!wb || m==31))

theorem outside_iff (wb q ld : Bool) (op : BitVec 4) (sz : BitVec 2) (n m d : BitVec 5) :
    outside (word wb q ld op sz n m d)=(!acceptedSelector wb q op m) := by
  rw [independent]
  exact (by decide +kernel : ∀ (w q : Bool) (op : BitVec 4) (m : BitVec 5),
    outside (word w q false op 0 0 m 0)=(!acceptedSelector w q op m)) wb q op m

/-- Each included (Q, post-index, Rm, opcode) leaves load/store, size, Rn and Rt free. -/
def count (p : Bool → Bool → BitVec 4 → BitVec 5 → Bool) := ((List.range 2048).countP fun j =>
  let v := BitVec.ofNat 11 j
  let wb := v.getLsbD 10
  let m := v.extractLsb' 0 5
  (wb || m==0) && p wb (v.getLsbD 9) (v.extractLsb' 5 4) m) * 2^13

theorem census : count (fun _ _ _ _ => true)=8650752 ∧
    count (fun wb q op m => outside (word wb q false op 0 0 m 0))=6201344 ∧
    count acceptedSelector=2449408 := by decide +kernel

#print axioms complete
#print axioms fields
#print axioms fixed
#print axioms independent
#print axioms outside_iff
#print axioms census
end HOLBridge.Physical.StructureOutside
