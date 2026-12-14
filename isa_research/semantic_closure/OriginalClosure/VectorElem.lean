import OriginalClosure.VectorDecode

namespace OriginalClosure.Vector
open SemanticFP.Procedure

structure Slices where
  readCheck : Nat
  readLast : Nat
  writeCheck : Nat
  writeNext : Nat
  writeLast : Nat
  deriving DecidableEq, Repr

private def checkRow : Reader Nat := do
  nat (← one 4 (tokens! "assert e >= 0 && ( e + ? ) * size <= N ;"))

def parseSlices : Reader Slices := do
  expect 0 (tokens! "bits ( size ) Elem [ bits ( N ) vector , integer e , integer size ]")
  let readCheck ← checkRow
  let readLast ← nat (← one 4 (tokens! "return vector < e * size + size - ? : e * size > ;"))
  expect 0 (tokens! "bits ( size ) Elem [ bits ( N ) vector , integer e ]")
  expect 4 (tokens! "return Elem [ vector , e , size ] ;")
  expect 0 (tokens! "Elem [ bits ( N ) & vector , integer e , integer size ] = bits ( size ) value")
  let writeCheck ← checkRow
  let [next,last] ← takeRow 4 (tokens! "vector < ( e + ? ) * size - ? : e * size > = value ;") | failure
  expect 4 (tokens! "return ;")
  expect 0 (tokens! "Elem [ bits ( N ) & vector , integer e ] = bits ( size ) value")
  expect 4 (tokens! "Elem [ vector , e , size ] = value ;")
  expect 4 (tokens! "return ;")
  return ⟨readCheck,readLast,writeCheck,← nat next,← nat last⟩

set_option cbv.maxSteps 1000000
theorem slices_parsed : readAll parseSlices VectorXML.elem=some ⟨1,1,1,1,1⟩ := by cbv

def slices := (readAll parseSlices VectorXML.elem).get (by rw [slices_parsed]; rfl)
theorem slices_eq : slices=⟨1,1,1,1,1⟩ := by simp [slices,slices_parsed]

def range (write : Bool) (n e width : Nat) : Option (Nat × Nat) := do
  let lo := e*width
  let check := if write then slices.writeCheck else slices.readCheck
  guard ((e+check)*width≤n && width>0)
  let hi := if write then (e+slices.writeNext)*width-slices.writeLast else lo+width-slices.readLast
  return (lo,hi+1-lo)

theorem range_eq (write : Bool) (n e width : Nat) :
    range write n e width = (if (e+1)*width≤n ∧ width>0 then some (e*width,width) else none) := by
  cases write <;> simp only [range,slices_eq,↓reduceIte,Nat.add_mul,one_mul]
  all_goals
    by_cases ok : e*width+width≤n ∧ width>0
    · have size : e*width+width-1+1-e*width=width := by omega
      simp [ok,size]
    · simp [guard,ok]

def packed (lo hi : UInt64) : BitVec 128 := hi.toBitVec ++ lo.toBitVec

def readLane (x : BitVec 128) (i : Nat) : Option UInt64 := do
  let (start,w) ← range false 128 i 64
  guard (w=64)
  return ⟨x.extractLsb' start 64⟩

theorem reads (lo hi : UInt64) : readLane (packed lo hi) 0=some lo ∧ readLane (packed lo hi) 1=some hi := by
  have l : (packed lo hi).extractLsb' 0 64=lo.toBitVec :=
    BitVec.extractLsb'_append_eq_right (a:=hi.toBitVec) (b:=lo.toBitVec)
  have h : (packed lo hi).extractLsb' 64 64=hi.toBitVec :=
    BitVec.extractLsb'_append_eq_left (a:=hi.toBitVec) (b:=lo.toBitVec)
  simp [readLane,range_eq,l,h]

theorem packed_bit (lo hi : UInt64) (i : Nat) :
    (packed lo hi).getLsbD i=(if i<64 then lo.toBitVec.getLsbD i else hi.toBitVec.getLsbD (i-64)) :=
  BitVec.getLsbD_append (x:=hi.toBitVec) (y:=lo.toBitVec)

/-- The assignment form copies exactly the indicated slice and preserves each other bit. -/
def replaceBits {n width} (x : BitVec n) (start : Nat) (v : BitVec width) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin n =>
    if start≤j.val ∧ j.val<start+width then v.getLsbD (j.val-start) else x.getLsbD j.val))).cast (by simp)

theorem replacement_bit {n width} (x : BitVec n) (start : Nat) (v : BitVec width) (i : Nat) (h : i<n) :
    (replaceBits x start v).getLsbD i =
      (if start ≤ i ∧ i < start+width then v.getLsbD (i-start) else x.getLsbD i) := by
  simp only [replaceBits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa using h)]
  simp [h]

def writeLane (x : BitVec 128) (i : Nat) (v : UInt64) : Option (BitVec 128) := do
  let (start,w) ← range true 128 i 64
  guard (w=64)
  return replaceBits x start v.toBitVec

theorem writes (lo hi value : UInt64) :
    writeLane (packed lo hi) 0 value=some (packed value hi) ∧
    writeLane (packed lo hi) 1 value=some (packed lo value) := by
  simp only [writeLane,range_eq]
  have first : replaceBits (packed lo hi) 0 value.toBitVec=packed value hi := by
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    rw [replacement_bit _ _ _ _ bound]
    by_cases small : i<64 <;> simp [packed_bit,small]
  have last : replaceBits (packed lo hi) 64 value.toBitVec=packed lo value := by
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    rw [replacement_bit _ _ _ _ bound]
    simp only [packed_bit]
    by_cases small : i<64 <;> simp [small,bound,show 64+64=128 by decide,show (64 ≤ i) ↔ ¬ i < 64 by omega]
  simp [first,last]

end OriginalClosure.Vector
