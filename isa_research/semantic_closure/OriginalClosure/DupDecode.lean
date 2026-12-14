import FreshFP.FFTCore
import OriginalClosure.VectorExecute
import MoveXML

namespace OriginalClosure.Dup
open SemanticFP.Procedure FreshFP

structure Rule where
  ceiling : Nat
  limited : Nat
  unitBits : Nat
  wide : Nat
  narrow : Nat
  deriving DecidableEq, Repr

private def decodeRule : Reader Rule := do
  expect 0 (tokens! "integer d = UInt ( Rd ) ;")
  expect 0 (tokens! "integer n = UInt ( Rn ) ;")
  expect 0 (tokens! "integer size = LowestSetBit ( imm5 ) ;")
  let max ← nat (← one 0 (tokens! "if size > ? then UNDEFINED ;"))
  let limited ← nat (← one 0 (tokens! "if size == ? && Q == '0' then UNDEFINED ;"))
  let unitBits ← nat (← one 0 (tokens! "integer esize = ? < < size ;"))
  let [w,n] ← takeRow 0 (tokens! "integer datasize = if Q == '1' then ? else ? ;") | failure
  expect 0 (tokens! "integer elements = datasize DIV esize ;")
  return ⟨max,limited,unitBits,← nat w,← nat n⟩

private def lowestRule : Reader (Nat × Nat) := do
  expect 0 (tokens! "integer LowestSetBit ( bits ( N ) x )")
  let [first,below] ← takeRow 4 (tokens! "for i = ? to N - ?") | failure
  expect 8 (tokens! "if x < i > == '1' then return i ;")
  expect 4 (tokens! "return N ;")
  return (← nat first,← nat below)

set_option cbv.maxSteps 1500000
theorem parsed : readAll decodeRule MoveXML.decodeDup=some ⟨3,3,8,128,64⟩ ∧
    readAll lowestRule MoveXML.lowest=some (0,1) := by cbv

def lowest (imm : BitVec 5) : Option Nat := do
  let (start,below) ← readAll lowestRule MoveXML.lowest
  return ((List.range' start (5-below+1-start)).find? imm.getLsbD).getD 5

def geometry (q : Bool) (imm : BitVec 5) : Option (Nat × Nat × Nat) := do
  let spec ← readAll decodeRule MoveXML.decodeDup
  let size ← lowest imm
  guard (size≤spec.ceiling && !(size==spec.limited && !q))
  let element := spec.unitBits <<< size
  let data := if q then spec.wide else spec.narrow
  return (element,data,data/element)

def sizeOf (imm : BitVec 5) := ((List.range 5).find? imm.getLsbD).getD 5

theorem geometry_eq (q : Bool) (imm : BitVec 5) :
    geometry q imm=(let size := sizeOf imm
      if size≤3 ∧ (size≠3 ∨ q=true) then
        let e := 8 <<< size
        let w := if q then 128 else 64
        some (e,w,w/e) else none) := by
  simp only [geometry,lowest,parsed.1,parsed.2]
  change (do let k := sizeOf imm
             guard (decide (k≤3) && !(k==3 && !q))
             let e := 8 <<< k
             let w := if q then 128 else 64
             return (e,w,w/e) : Option (Nat × Nat × Nat)) = _
  cases q <;> by_cases eq : sizeOf imm=3 <;> by_cases le : sizeOf imm≤3 <;> simp [eq,le,guard] at *

private def fast (q : Bool) (imm : BitVec 5) :=
  let k := sizeOf imm
  if k≤3 ∧ (k≠3 ∨ q=true) then
    let e := 8 <<< k
    let w := if q then 128 else 64
    some (e,w,w/e) else none

theorem double_aliases : ∀ q : Bool, ∀ imm : Fin 32,
    fast q (BitVec.ofFin imm)=some (64,128,2) ↔ q=true ∧ (imm.val=8 ∨ imm.val=24) := by decide +kernel

theorem families : ((List.range 32).filter fun i => (fast false (BitVec.ofNat 5 i)).isSome).length=28 ∧
    ((List.range 32).filter fun i => (fast true (BitVec.ofNat 5 i)).isSome).length=30 := by decide +kernel

theorem two_lanes (q : Bool) (imm : BitVec 5) :
    geometry q imm=some (64,128,2) ↔ q=true ∧ (imm.toNat=8 ∨ imm.toNat=24) := by
  rw [geometry_eq]
  exact double_aliases q imm.toFin

def diagram := FPControl.diagram MoveXML.classDup MoveXML.encodingDup
theorem source_mask : diagram=some ⟨⟨0xbfe0fc00,0x0e000c00⟩,
    [("Rd",0,5),("Rn",5,5),("imm4",11,4),("imm5",16,5),("op",29,1),("Q",30,1)]⟩ := by cbv

def pack (q : Bool) (imm d n : BitVec 5) : BitVec 32 :=
  0#1 ++ BitVec.ofBool q ++ 112#9 ++ imm ++ 3#6 ++ n ++ d

/-- This covers all 1,024 register pairs. The two words differ in the ignored bit alone. -/
theorem old_partition : ∀ d n : Fin 32,
    FFTCore.decode (pack true 8 (BitVec.ofFin d) (BitVec.ofFin n)).toNat=some (.dup d.val n.val) ∧
    FFTCore.decode (pack true 24 (BitVec.ofFin d) (BitVec.ofFin n)).toNat=none := by decide +kernel

end OriginalClosure.Dup
