import WideByteMap

namespace HOLBridge.Shuffle
open Arm64

def lane (acc x : BitVec 128) (esize src dst : Nat) : BitVec 128 :=
  acc ||| ((((x >>> src) &&& BitVec.ofNat 128 (2^esize-1))) <<< dst)

def mix (q : Bool) (z : BitVec 2) (k p : Nat) (ld : Bool) (get : Nat → BitVec 128) : BitVec 128 :=
  let esize := 8 <<< z.toNat
  let lanes := (if q then 128 else 64)/esize
  (List.range lanes).foldl (fun acc j =>
    let idx := if ld then j*k+p else p*lanes+j
    let src := if ld then idx/lanes else idx%k
    let slot := if ld then idx%lanes else idx/k
    lane acc (get src) esize (slot*esize) (j*esize)) 0#128

private theorem mask (z : BitVec 2) :
    BitVec.ofNat 128 (2^(8 <<< z.toNat)-1)=(1#128 <<< (8 <<< z.toNat))-1#128 := by
  revert z
  decide +kernel

theorem store (q : Bool) (z : BitVec 2) (k p : Nat) (d r : BitVec 5) (vs : BitVec 5 → BitVec 128)
    (h : (r-d).toNat=p) :
    simdInterleaveChunk q z k d vs r=mix q z k p false (fun j => vs (d+BitVec.ofNat 5 j)) := by
  simp only [simdInterleaveChunk,mix,lane,getSimdLane,h,Bool.false_eq_true,↓reduceIte,mask]

theorem load (q : Bool) (z : BitVec 2) (k p : Nat) (a b c d : BitVec 128) :
    simdDeinterleaveReg q z k p a b c d=mix q z k p true (fun j => match j with
      | 0 => a | 1 => b | 2 => c | _ => d) := by
  simp only [simdDeinterleaveReg,mix,lane,getSimdLane,↓reduceIte,mask]
  congr 1

#print axioms store
#print axioms load
end HOLBridge.Shuffle
