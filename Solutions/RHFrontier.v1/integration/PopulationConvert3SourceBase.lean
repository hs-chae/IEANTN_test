/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FFTConvertBoundSource
import PopulationFFT3RecursiveAST
import PopulationConvert3Arithmetic

set_option autoImplicit false
set_option maxHeartbeats 0
namespace RHFrontier.PopulationFFT.Source3
open GoldbachDirect GoldbachDirect.Semantics RH080Next RH080Next.FFTPV WordArrays
open SourceLocals SourceScalarSlots SourceBindings
open RH080Next.FFTPV.ConvertBoundSource

def result (data : ℕ → ℕ) (start : ℕ) : ℕ :=
  if allZero data start 3 3 then Convert3.convert (data start) (data (start+1)) (data (start+2))
  else Convert3.sentinel

theorem upper_zero_iff (data : ℕ → ℕ) (start : ℕ) :
    allZero data start 3 3 = true ↔
      data (start+3)=0 ∧ data (start+4)=0 ∧ data (start+5)=0 := by
  simp [allZero]

theorem converted_magnitude (data : ℕ → ℕ) (start : ℕ)
    (digits : ∀ k, k < 6 → data (start+k) < base) :
    result data start =
      if FFT.Limbs.magnitude base 6 (fun k => data (start+k)) < 2^64
      then FFT.Limbs.magnitude base 6 (fun k => data (start+k)) else sentinel := by
  have ha : data start < Convert3.base := by simpa [Convert3.base, base] using digits 0 (by norm_num)
  have hb : data (start+1) < Convert3.base := by simpa [Convert3.base, base] using digits 1 (by norm_num)
  have form : FFT.Limbs.magnitude base 6 (fun k => data (start+k)) =
      data start + base * data (start+1) + base^2 * data (start+2) +
        base^3 * data (start+3) + base^4 * data (start+4) + base^5 * data (start+5) := by
    simp [FFT.Limbs.magnitude, Finset.sum_range_succ]
    ring
  by_cases hz : allZero data start 3 3 = true
  · obtain ⟨h3,h4,h5⟩ := (upper_zero_iff data start).mp hz
    rw [result, if_pos hz, Convert3.convert_eq _ _ _ ha hb]
    simp only [form, h3, h4, h5, Nat.mul_zero, Nat.add_zero]
    simp only [Convert3.packed, Convert3.high, Convert3.low, Convert3.wordLimit,
      Convert3.base, base, Convert3.sentinel, sentinel]
    simp only [show (2 : ℕ)^64 - 1 = 18446744073709551615 by decide,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  · have notzero := (upper_zero_iff data start).not.mp hz
    have large : 2^64 ≤ FFT.Limbs.magnitude base 6 (fun k => data (start+k)) := by
      rw [form]
      norm_num [base] at *
      omega
    simp only [result, if_neg hz, if_neg (Nat.not_lt.mpr large)]
    rfl

theorem result_fits (data : ℕ → ℕ) (start : ℕ)
    (digits : ∀ k, k < 6 → data (start+k) < base) : result data start < 2^64 := by
  rw [converted_magnitude data start digits]
  split
  · assumption
  · norm_num [sentinel]

theorem slot_declare_other {F : Type} {before after : State F}
    {id owner : Nat} {oldtype newtype : CType} {oldvalue newvalue : Value} {cname : String}
    (h : Slot before id owner oldtype oldvalue)
    (d : Declaration before after cname newtype newvalue)
    (different : id≠before.nextObject) : Slot after id owner oldtype oldvalue :=
  ⟨h.storable,by rw [d.outside id different];exact h.object⟩

/-- Both actual parameters and i=3 are born through the real declaration
semantics; no initial application locals are supplied. -/
theorem initialize_parameters3 {F : Type} {entry : State F}
    {object size start : Nat} {data : Nat→Nat}
    (well : WellScoped entry) (emptyEnv : entry.environment=[])
    (array : WordArrayRep entry object size data) (bound : start+6≤ size)
    (digits : ∀k,k<6 → data (start+k)<base) :
    ∃sa sn si,
      entry.declare (.pointer .u64) "a" (some (.pointer (wordPointer object start)))=some sa ∧
      sa.declare .u64 "n" (some (.integer (integer64 6)))=some sn ∧
      sn.declare .u64 "i" (some (.integer (integer64 3)))=some si ∧
      View si object size start (paramIds entry.nextObject) entry.scope data 3 :=  by
  obtain ⟨sa,da⟩ := ZeroFrame.declare_exists well _ "a" _ (CompareSource.pointer_storable object start)
  have wa := wellScoped_declare well da
  obtain ⟨sn,dn⟩ := ZeroFrame.declare_exists wa _ "n" _ (ZeroFrame.u64_storable 6 (by norm_num))
  have wn := wellScoped_declare wa dn
  obtain ⟨si,di⟩ := ZeroFrame.declare_exists wn _ "i" _ (ZeroFrame.u64_storable 3 (by norm_num))
  have ia := declare_storable (CompareSource.pointer_storable object start) (CompareSource.pointer_storable object start).converted da
  have inum := declare_storable (ZeroFrame.u64_storable 6 (by norm_num)) (ZeroFrame.u64_storable 6 (by norm_num)).converted dn
  have ii := declare_storable (ZeroFrame.u64_storable 3 (by norm_num)) (ZeroFrame.u64_storable 3 (by norm_num)).converted di
  have oa := ia.nextObject
  have onum := inum.nextObject
  have sca := ia.scope
  have scn := inum.scope
  have old : object<entry.nextObject := well.objectIds _ _ array.2.1
  have lm : Locals si name type (paramIds entry.nextObject) entry.scope (values object start 3) := by
    constructor
    · intro v
      cases v <;> simp [paramIds,name,type,ii.environment,inum.environment,ia.environment,
        emptyEnv,oa,onum,scalarPointer,List.lookup]
    · intro v
      cases v with
      | a =>
        have h1 := slot_declare_other ia.slot inum (by omega)
        have h2 := slot_declare_other h1 ii (by omega)
        simpa only [paramIds,type,values] using h2
      | n =>
        have h1 := slot_declare_other inum.slot ii (by omega)
        simpa only [paramIds,type,values,oa,sca] using h1
      | i => simpa only [paramIds,type,values,oa,onum,sca,scn] using ii.slot
    · intro v w h
      cases v <;> cases w <;> simp_all [paramIds] <;> omega
    · rw [ii.nextScope,inum.nextScope,ia.nextScope]
      exact well.current
  have host : si.mode=.host := ii.mode.trans (inum.mode.trans (ia.mode.trans array.1))
  refine ⟨sa,sn,si,da,dn,di,⟨host,?_,array.2.2⟩,lm,?_,bound,digits,by norm_num,wellScoped_declare wn di⟩
  · rw [ii.outside object (by omega),inum.outside object (by omega),ia.outside object (by omega)]
    exact array.2.1
  · intro v;cases v <;> simp only [paramIds] <;> omega



def lit (n : ℕ) : Expr := .literal (.integer n "ULL")
def guardN : Stmt := .ite (.binary .lt (.variable "n") (lit 3)) (.block [returnSentinel]) none
def declaration3 : Stmt := .declare .u64 "i" (some (lit 3))
def guard0 : Stmt := .ite (.binary .ge (.index (.variable "a") (lit 0)) (lit base))
  (.block [returnSentinel]) none
def guard1 : Stmt := .ite (.binary .ge (.index (.variable "a") (lit 1)) (lit base))
  (.block [returnSentinel]) none
def guard2 : Stmt := .ite (.binary .gt (.index (.variable "a") (lit 2)) (lit 18))
  (.block [returnSentinel]) none
def highExpr : Expr := .paren (.binary .mul (lit (base^2)) (.index (.variable "a") (lit 2)))
def highDecl : Stmt := .declare .u64 "high" (some highExpr)
def lowDecl : Stmt := .declare .u64 "low" (some lowerExpression)
def overflowExpr : Expr := .binary .gt (.variable "low")
  (.paren (.binary .sub (lit sentinel) (.variable "high")))
def overflowGuard : Stmt := .ite overflowExpr (.block [returnSentinel]) none
def packedExpr : Expr := .paren (.binary .add (.variable "high") (.variable "low"))
def returnPacked : Stmt := .returnValue (some packedExpr)
def tailStatements : List Stmt := [guard0,guard1,guard2,highDecl,lowDecl,overflowGuard,returnPacked]
def statements : List Stmt := [guardN,declaration3,loop] ++ tailStatements

theorem actual_body : PopulationFFT3RecursivePV.convert_bound_ast.body = .block statements := by
  rfl

theorem binary64_ge (a b : ℕ) (ha : a < 2^64) (hb : b < 2^64) :
    Integer.binary .ge (integer64 a) (integer64 b) = some (.boolean (decide (b ≤ a))) := by
  change some (Integer.boolean ((Integer.cast .u64 (b : Int)).toInt ≤
    (Integer.cast .u64 (a : Int)).toInt)) = _
  rw [cast64_exact a ha, cast64_exact b hb, integer64_toInt, integer64_toInt]
  congr 2
  simp

theorem literal_index_eval {F : Type} (context : Context F) {before : State F}
    {object size start owner i : ℕ} {ids : Var → ℕ} {data : ℕ → ℕ}
    (h : View before object size start ids owner data i) (k : ℕ) (hk : k < 6) :
    Eval context before (.index (.variable "a") (lit k))
      (.integer (integer64 (data (start+k)))) before := by
  exact .load (.index (.variable (h.locals.lookup Var.a) (h.locals.read Var.a))
    (.literal (.integer k "ULL") _ (.integer (integer64 k)) (by
      have hk64 : k < 2^64 := by omega
      simp [Literal.value, hk64, integer64] <;> omega))
    (slice_pointer_add h.array (by have hb := h.bound; omega)))
      (word_load h.array (by have hb := h.bound; omega))

theorem view_declare_extra {F : Type} {before after : State F}
    {object size start owner i : ℕ} {ids : Var → ℕ} {data : ℕ → ℕ}
    (h : View before object size start ids owner data i)
    {cname : String} {value : Value}
    (declared : before.declare .u64 cname (some value) = some after)
    (d : Declaration before after cname .u64 value)
    (different : ∀ v, name v ≠ cname) :
    View after object size start ids owner data i := by
  have old : object < before.nextObject := h.well.objectIds _ _ h.array.2.1
  have lm : Locals after name type ids owner (values object start i) := by
    refine ⟨?_, ?_, h.locals.distinct, ?_⟩
    · intro v
      rw [d.environment]
      simpa [List.lookup, show (name v == cname) = false from by simp [different v]] using h.locals.lookup v
    · intro v
      have hv := h.well.objectIds _ _ (h.locals.slots v).object
      exact slot_declare_other (h.locals.slots v) d (by omega)
    · rw [d.nextScope]
      exact h.locals.bound
  refine ⟨⟨d.mode.trans h.array.1, ?_, h.array.2.2⟩, lm, h.separate,
    h.bound, h.digits, h.active, wellScoped_declare h.well declared⟩
  rw [d.outside object (ne_of_lt old)]
  exact h.array.2.1

theorem literal_eval {F : Type} (context : Context F) (before : State F)
    (n : ℕ) (hn : n < 2^64) :
    Eval context before (lit n) (.integer (integer64 n)) before := by
  exact .literal (.integer n "ULL") _ (.integer (integer64 n)) (by
    change (if n < 2^64 then some (Value.integer (integer64 n)) else none) = _
    rw [if_pos hn])

theorem index_ge_eval {F : Type} (context : Context F) {before : State F}
    {object size start owner i : ℕ} {ids : Var → ℕ} {data : ℕ → ℕ}
    (h : View before object size start ids owner data i) (k : ℕ) (hk : k < 6)
    (b : ℕ) (hb : b < 2^64) :
    Eval context before (.binary .ge (.index (.variable "a") (lit k)) (lit b))
      (.integer (.boolean (decide (b ≤ data (start+k))))) before := by
  have hd := h.digits k hk
  have hd64 : data (start+k) < 2^64 := by dsimp [base] at hd; omega
  exact .binaryLR (literal_index_eval context h k hk) (literal_eval context before b hb)
    (by simp only [binary, binary64_ge _ _ hd64 hb, Option.map_some])

theorem index_gt_eval {F : Type} (context : Context F) {before : State F}
    {object size start owner i : ℕ} {ids : Var → ℕ} {data : ℕ → ℕ}
    (h : View before object size start ids owner data i) (k : ℕ) (hk : k < 6)
    (b : ℕ) (hb : b < 2^64) :
    Eval context before (.binary .gt (.index (.variable "a") (lit k)) (lit b))
      (.integer (.boolean (decide (b < data (start+k))))) before := by
  have hd := h.digits k hk
  have hd64 : data (start+k) < 2^64 := by dsimp [base] at hd; omega
  exact .binaryLR (literal_index_eval context h k hk) (literal_eval context before b hb)
    (by simp only [binary, CompareSource.binary64_gt _ _ hd64 hb, Option.map_some])

theorem high_eval {F : Type} (context : Context F) {before : State F}
    {object size start owner i : ℕ} {ids : Var → ℕ} {data : ℕ → ℕ}
    (h : View before object size start ids owner data i) (hc : data (start+2) ≤ 18) :
    Eval context before highExpr (.integer (integer64 (base^2 * data (start+2)))) before := by
  have hp : base^2 * data (start+2) < 2^64 := by norm_num [base] at *; omega
  have hd64 : data (start+2) < 2^64 := by omega
  exact .paren (.binaryLR (literal_eval context before (base^2) (by norm_num [base]))
    (literal_index_eval context h 2 (by norm_num))
    (by simp only [binary, binary64_mul _ _ (by norm_num [base]) hd64 hp, Option.map_some]))

theorem overflow_eval {F : Type} (context : Context F) (before : State F)
    (H L : ℕ) (pH pL : Pointer)
    (lookupH : before.environment.lookup "high" = some pH)
    (lookupL : before.environment.lookup "low" = some pL)
    (loadH : before.load pH = some (.integer (integer64 H)))
    (loadL : before.load pL = some (.integer (integer64 L)))
    (hH : H ≤ sentinel) (hL : L < 2^64) :
    Eval context before overflowExpr (.integer (.boolean (decide (sentinel-H < L)))) before := by
  have hH64 : H < 2^64 := by norm_num [sentinel] at hH; omega
  have hsub : sentinel-H < 2^64 := by norm_num [sentinel] at *; omega
  have subtract : Eval context before (.paren (.binary .sub (lit sentinel) (.variable "high")))
      (.integer (integer64 (sentinel-H))) before :=
    .paren (.binaryLR (literal_eval context before sentinel (by norm_num [sentinel]))
      (.variable lookupH loadH)
      (by simp only [binary, binary64_sub _ _ (by norm_num [sentinel]) hH64 hH, Option.map_some]))
  exact .binaryLR (.variable lookupL loadL) subtract
    (by simp only [binary, CompareSource.binary64_gt _ _ hL hsub, Option.map_some])

theorem packed_eval {F : Type} (context : Context F) (before : State F)
    (H L : ℕ) (pH pL : Pointer)
    (lookupH : before.environment.lookup "high" = some pH)
    (lookupL : before.environment.lookup "low" = some pL)
    (loadH : before.load pH = some (.integer (integer64 H)))
    (loadL : before.load pL = some (.integer (integer64 L)))
    (safe : H + L < 2^64) :
    Eval context before packedExpr (.integer (integer64 (H+L))) before := by
  exact .paren (.binaryLR (.variable lookupH loadH) (.variable lookupL loadL)
    (by simp only [binary, binary64_add _ _ (by omega) (by omega) safe, Option.map_some]))

end RHFrontier.PopulationFFT.Source3

#print axioms RHFrontier.PopulationFFT.Source3.upper_zero_iff
#print axioms RHFrontier.PopulationFFT.Source3.converted_magnitude
#print axioms RHFrontier.PopulationFFT.Source3.result_fits
#print axioms RHFrontier.PopulationFFT.Source3.slot_declare_other
#print axioms RHFrontier.PopulationFFT.Source3.initialize_parameters3
#print axioms RHFrontier.PopulationFFT.Source3.actual_body
#print axioms RHFrontier.PopulationFFT.Source3.binary64_ge
#print axioms RHFrontier.PopulationFFT.Source3.literal_index_eval
#print axioms RHFrontier.PopulationFFT.Source3.view_declare_extra
#print axioms RHFrontier.PopulationFFT.Source3.literal_eval
#print axioms RHFrontier.PopulationFFT.Source3.index_ge_eval
#print axioms RHFrontier.PopulationFFT.Source3.index_gt_eval
#print axioms RHFrontier.PopulationFFT.Source3.high_eval
#print axioms RHFrontier.PopulationFFT.Source3.overflow_eval
#print axioms RHFrontier.PopulationFFT.Source3.packed_eval
