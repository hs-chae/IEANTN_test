import OriginalClosure.DupDecode

namespace OriginalClosure.Dup
open SemanticFP.Procedure FreshFP

structure Body where
  first : Nat
  below : Nat
  deriving DecidableEq, Repr

private def readBody : Reader Body := do
  expect 0 (tokens! "CheckFPAdvSIMDEnabled64 ( ) ;")
  expect 0 (tokens! "bits ( esize ) element = X [ n ] ;")
  expect 0 (tokens! "bits ( datasize ) result ;")
  let [a,b] ← takeRow 0 (tokens! "for e = ? to elements - ?") | failure
  expect 4 (tokens! "Elem [ result , e , esize ] = element ;")
  expect 0 (tokens! "V [ d ] = result ;")
  return ⟨← nat a,← nat b⟩

structure GPR where
  top : Nat
  widths : List Nat
  zero : Nat
  below : Nat
  deriving DecidableEq, Repr

private def readGPR : Reader GPR := do
  expect 0 (tokens! "X [ integer n ] = bits ( width ) value")
  expect 4 (tokens! "assert n >= 0 && n <= 31 ;")
  expect 4 (tokens! "assert width IN { 32 , 64 } ;")
  expect 4 (tokens! "if n != 31 then")
  expect 8 (tokens! "_R [ n ] = ZeroExtend ( value ) ;")
  expect 4 (tokens! "return ;")
  expect 0 (tokens! "bits ( width ) X [ integer n ]")
  let top ← nat (← one 4 (tokens! "assert n >= 0 && n <= ? ;"))
  let [a,b,c,d] ← takeRow 4 (tokens! "assert width IN { ? , ? , ? , ? } ;") | failure
  let zeroReg ← nat (← one 4 (tokens! "if n != ? then"))
  let below ← nat (← one 8 (tokens! "return _R [ n ] < width - ? : 0 > ;"))
  expect 4 (tokens! "else")
  expect 8 (tokens! "return Zeros ( width ) ;")
  return ⟨top,[← nat a,← nat b,← nat c,← nat d],zeroReg,below⟩

set_option cbv.maxSteps 3000000
theorem body_parsed : readAll readBody MoveXML.executeDup=some ⟨0,1⟩ ∧
    readAll readGPR MoveXML.gpr=some ⟨31,[8,16,32,64],31,1⟩ := by cbv

def xread (x : Nat → UInt64) (n width : Nat) : Option UInt64 := do
  let port ← readAll readGPR MoveXML.gpr
  guard (n≤port.top && port.widths.contains width)
  if n=port.zero then return 0
  return ⟨((x n).toBitVec.extractLsb' 0 (width-port.below+1)).setWidth 64⟩

theorem x64 (x : Nat → UInt64) (n : Fin 32) :
    xread x n.val 64=some (if n.val=31 then 0 else x n.val) := by
  have bound : n.val≤31 := by omega
  by_cases zero : n.val=31 <;> simp [xread,body_parsed.2,zero,bound]

/-- Each source assignment writes its addressed slice of the initially unknown result. -/
def fill (data width : Nat) (element : UInt64) (initial : BitVec 128) : Option (BitVec 128) := do
  let rule ← readAll readBody MoveXML.executeDup
  let count := data/width
  (List.range' rule.first (count-rule.below+1-rule.first)).foldlM (fun result i => do
    let (start,size) ← Vector.range true data i width
    guard (size=width)
    return Vector.replaceBits result start (element.toBitVec.extractLsb' 0 width)) initial

theorem filled_double (element : UInt64) (initial : BitVec 128) :
    fill 128 64 element initial=some (Vector.packed element element) := by
  have schedule : List.range' 0 (128/64-1+1-0)=[0,1] := by decide
  rw [←Vector.repack initial]
  let lo : UInt64 := ⟨initial.extractLsb' 0 64⟩
  let hi : UInt64 := ⟨initial.extractLsb' 64 64⟩
  have left := (Vector.writes lo hi element).1
  have right := (Vector.writes element hi element).2
  simp [Vector.writeLane,Vector.range_eq] at left right
  simp [fill,body_parsed.1,schedule,Vector.range_eq,BitVec.extractLsb'_eq_self,←left,←right,lo,hi]

def layout := diagram.get (by rw [source_mask]; rfl)
theorem code : layout.code=⟨0xbfe0fc00,0x0e000c00⟩ := by simp [layout,source_mask]

def fields (w : BitVec 32) : Option (Bool × BitVec 5 × Fin 32 × Fin 32) := do
  guard (w &&& BitVec.ofNat 32 layout.code.mask=BitVec.ofNat 32 layout.code.value)
  let get := fun name => layout.fields.find? (fun x => x.1==name)
  let (_,qi,_) ← get "Q"
  let (_,ii,_) ← get "imm5"
  let (_,di,_) ← get "Rd"
  let (_,ni,_) ← get "Rn"
  return (w.getLsbD qi,w.extractLsb' ii 5,(w.extractLsb' di 5).toFin,(w.extractLsb' ni 5).toFin)

theorem packed_fields (q : Bool) (imm d n : BitVec 5) : fields (pack q imm d n)=some (q,imm,d.toFin,n.toFin) := by
  have mask : pack q imm d n &&& 0xbfe0fc00#32=0x0e000c00#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> cases q <;> unfold pack <;> bv_normalize
  have xd : (pack q imm d n).extractLsb' 0 5=d := by cases q <;> unfold pack <;> bv_normalize
  have xn : (pack q imm d n).extractLsb' 5 5=n := by cases q <;> unfold pack <;> bv_normalize
  have xi : (pack q imm d n).extractLsb' 16 5=imm := by cases q <;> unfold pack <;> bv_normalize
  have xq : (pack q imm d n).getLsbD 30=q := by cases q <;> unfold pack <;> bv_normalize
  simp only [fields,layout,source_mask,Option.get_some]
  change (do guard (pack q imm d n &&& 0xbfe0fc00#32=0x0e000c00#32)
             return ((pack q imm d n).getLsbD 30,(pack q imm d n).extractLsb' 16 5,
               ((pack q imm d n).extractLsb' 0 5).toFin,((pack q imm d n).extractLsb' 5 5).toFin)
           : Option (Bool × BitVec 5 × Fin 32 × Fin 32))=_
  simp only [mask,xd,xn,xi,xq]
  simp

end OriginalClosure.Dup
