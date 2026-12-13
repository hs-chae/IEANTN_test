import ASLLang.ArithmeticRules

namespace BinaryLCM.LanguageReference.Arithmetic
open SExpr

inductive Param | start | width deriving BEq, DecidableEq, Repr
structure Slice where
  low : Param
  length : Param
  deriving BEq, DecidableEq, Repr

private def param : SExpr → Option Param
  | .a "start" => some .start
  | .a "len" => some .width
  | _ => none

/-- Specialize the complete logical ACL2 slices_sub body, including the endian order of
    logapp, recursive tail call, nfixes, empty slice list and returned length. -/
def readSlice (src : List SExpr.Chunk) : Option Slice := do
  let [.l [.l [.a "srcval",.a "integerp"],.l [.a "vslices",.a "intpairlist-p"]],
    .a ":returns",.l _,.a ":short",.a _,.a ":guard-debug",.a "t",expr] ← definition "slices_sub" src | none
  let [.l [.a "atom",.a "vslices"], .l [.a "intpair",.a "0",.a "0"],nonempty] ← app "if" expr | none
  let [.l bindings, .l [.a "intpair", .l [.a "+",.a "len",.a "dstval_rest.first"],.a "val"]] ←
    app "b*" nonempty | none
  let [.l [.l [.a "intpair",.a "first_vslice"], .l [.a "car",.a "vslices"]],
       .l [.a "rest", .l [.a "cdr",.a "vslices"]],
       .l [.l [.a "intpair",.a "dstval_rest"], .l [.a "slices_sub",.a "srcval",.a "rest"]],
       .l [.a "start",.l [.a "nfix",.a "first_vslice.first"]],
       .l [.a "len",.l [.a "nfix",.a "first_vslice.second"]],
       .l [.a "srcpart",.l [.a "bitops::part-select",.a "srcval",.a ":low",lo,.a ":width",len]],
       .l [.a "val",.l [.a "logapp",.a "dstval_rest.first",.a "dstval_rest.second",.a "srcpart"]]] := bindings | none
  return ⟨← param lo, ← param len⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 14000000 in
theorem slice_checked : readSlice Input.sliceSub = some ⟨.start,.width⟩ := by decide +kernel

def actualSlice := (readSlice Input.sliceSub).get (slice_checked ▸ rfl)
theorem actualSlice_eq : actualSlice = ⟨.start,.width⟩ :=
  Option.some.inj ((Option.some_get _).trans slice_checked)

def Param.val (s n : Nat) : Param → Nat | .start => s | .width => n

/-- ACL2 BITOPS::PART-SELECT at nonnegative coordinates and LOGAPP on natural words.
    Projection to a bitvector enforces the recorded output width. -/
def extract (q : Slice) (z : Int) (s n : Nat) : BitVec n :=
  let lo := q.low.val s n
  let wd := q.length.val s n
  (BitVec.ofInt wd (z / 2^lo)).setWidth n

def sliceList (q : Slice) (z : Int) : List (Nat × Nat) → Nat × Nat
  | [] => (0,0)
  | (s,n)::rest =>
    let tail := sliceList q z rest
    (n+tail.1, (extract q z s n).toNat <<< tail.1 ||| tail.2)

theorem singleton_slice (z : Int) (s n : Nat) :
    sliceList actualSlice z [(s,n)] = (n, (BitVec.ofInt n (z / 2^s)).toNat) := by
  rw [actualSlice_eq]
  change (n+0, ((BitVec.ofInt n (z / 2^s)).setWidth n).toNat <<< 0 ||| 0) = _
  rw [BitVec.setWidth_eq, Nat.shiftLeft_zero, Nat.or_zero, Nat.add_zero]

/-- The caller has a typed index 0 and width n. Its high bound n-1 is legal for n>0. -/
def lowSlice (z : Int) (n : Nat) : BitVec n := BitVec.ofNat n (sliceList actualSlice z [(0,n)]).2

theorem lowSlice_eq (z : Int) (n : Nat) : lowSlice z n = BitVec.ofInt n z := by
  rw [lowSlice,singleton_slice]
  change BitVec.ofNat n (BitVec.ofInt n (z / 2^0)).toNat = _
  rw [show (2 : Int)^0 = 1 by rfl, Int.ediv_one, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end BinaryLCM.LanguageReference.Arithmetic
