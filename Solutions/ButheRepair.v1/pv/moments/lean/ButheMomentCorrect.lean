/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheMomentPrimeProof
import ButhePackedMomentDecode
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.MomentPV.Execution
open GoldbachDirect
open ButheRepair.PackedMoments

def momentEnv (lo len i n count total : Nat) : Env :=
  [("total",total),("count",count),("n",n),("i",i),("lo",lo),("len",len)]
def momentCondition : Expr := .binary .lt (.variable "i") (.variable "len")
def momentPrimeCondition : Expr := .binary .gt
  (.call "buthe_is_prime" [.variable "n"]) (.literal (.integer 0 "ULL"))
def momentPrimeBody : Stmt := .block [
  .assign (.variable "count") (.paren (.binary .add (.variable "count")
    (.literal (.integer 1 "ULL")))),
  .assign (.variable "total") (.paren (.binary .add (.variable "total") (.variable "n")))]
def momentBody : Stmt := .block [
  .ite momentPrimeCondition momentPrimeBody none,
  .assign (.variable "n") (.paren (.binary .add (.variable "n")
    (.literal (.integer 1 "ULL")))),
  .assign (.variable "i") (.paren (.binary .add (.variable "i")
    (.literal (.integer 1 "ULL"))))]
def momentWhile : Stmt := .whileLoop momentCondition momentBody

theorem trueCount_succ (lo i : Nat) :
    trueCount lo (i+1) = trueCount lo i + if Nat.Prime (lo+i) then 1 else 0 := by
  simp only [trueCount,Finset.sum_range_succ]

theorem trueMoment_succ (lo i : Nat) :
    trueMoment lo (i+1) = trueMoment lo i + if Nat.Prime (lo+i) then lo+i else 0 := by
  simp only [trueMoment,Finset.sum_range_succ]

theorem moment_condition_run (lo len i n count total : Nat) :
    Derivation (.expression (momentEnv lo len i n count total) momentCondition
      (if i<len then 1 else 0)) := by
  apply Derivation.binary (a := i) (b := len)
  · exact .variable (by simp [lookup,momentEnv])
  · exact .variable (by simp [lookup,momentEnv])
  · rfl

theorem moment_prime_condition_run (lo len i n count total : Nat)
    (nLower : 2 ≤ n) (nUpper : n ≤ 10000000) :
    Derivation (.expression (momentEnv lo len i n count total) momentPrimeCondition
      (if Nat.Prime n then 1 else 0)) := by
  apply Derivation.binary (a := if Nat.Prime n then 1 else 0) (b := 0)
  · apply Derivation.exprCall (values := [n])
    · exact .argsCons (.variable (by simp [lookup,momentEnv])) .argsNil
    · exact is_prime_call n nLower nUpper
  · exact literal_run _ 0 _ (by norm_num [wordLimit])
  · by_cases prime : Nat.Prime n <;> simp [binary,prime]

theorem moment_prime_body_run (lo len i n count total : Nat)
    (countSafe : count+1 < wordLimit) (totalSafe : total+n < wordLimit) :
    Derivation (.statement (momentEnv lo len i n count total) momentPrimeBody
      (.continuing (momentEnv lo len i n (count+1) (total+n)))) := by
  change Derivation (.statement (momentEnv lo len i n count total) (.block _)
    (closeScope (momentEnv lo len i n count total)
      (.continuing (momentEnv lo len i n (count+1) (total+n)))))
  apply Derivation.block
  apply Derivation.seqNext (next := momentEnv lo len i n (count+1) total)
  · apply Derivation.assign (value := count+1)
    · apply Derivation.paren
      apply Derivation.binary (a := count) (b := 1)
      · exact .variable (by simp [lookup,momentEnv])
      · exact literal_run _ 1 _ (by norm_num [wordLimit])
      · simp only [binary,checked,countSafe,ite_true]
    · simp [assign,momentEnv]
  · apply Derivation.seqNext (next := momentEnv lo len i n (count+1) (total+n))
    · apply Derivation.assign (value := total+n)
      · apply Derivation.paren
        apply Derivation.binary (a := total) (b := n)
        · exact .variable (by simp [lookup,momentEnv])
        · exact .variable (by simp [lookup,momentEnv])
        · simp only [binary,checked,totalSafe,ite_true]
      · simp [assign,momentEnv]
    · exact .seqNil

theorem moment_body_run (lo len i n count total : Nat)
    (nLower : 2 ≤ n) (nUpper : n ≤ 10000000)
    (countSafe : count+1 < wordLimit) (totalSafe : total+n < wordLimit)
    (nSafe : n+1 < wordLimit) (iSafe : i+1 < wordLimit) :
    Derivation (.statement (momentEnv lo len i n count total) momentBody
      (.continuing (momentEnv lo len (i+1) (n+1)
        (count + if Nat.Prime n then 1 else 0)
        (total + if Nat.Prime n then n else 0)))) := by
  let nextCount := count + if Nat.Prime n then 1 else 0
  let nextTotal := total + if Nat.Prime n then n else 0
  have primeStep : Derivation (.statement (momentEnv lo len i n count total)
      (.ite momentPrimeCondition momentPrimeBody none)
      (.continuing (momentEnv lo len i n nextCount nextTotal))) := by
    by_cases prime : Nat.Prime n
    · simp only [nextCount,nextTotal,prime,ite_true]
      apply Derivation.ifTrue (value := 1)
      · simpa only [prime,ite_true] using moment_prime_condition_run lo len i n count total nLower nUpper
      · decide
      · exact moment_prime_body_run lo len i n count total countSafe totalSafe
    · simp only [nextCount,nextTotal,prime,ite_false,Nat.add_zero]
      apply Derivation.ifZero
      simpa only [prime,ite_false] using moment_prime_condition_run lo len i n count total nLower nUpper
  change Derivation (.statement (momentEnv lo len i n count total) (.block _)
    (closeScope (momentEnv lo len i n count total)
      (.continuing (momentEnv lo len (i+1) (n+1) nextCount nextTotal))))
  apply Derivation.block
  apply Derivation.seqNext primeStep
  apply Derivation.seqNext (next := momentEnv lo len i (n+1) nextCount nextTotal)
  · apply Derivation.assign (value := n+1)
    · apply Derivation.paren
      apply Derivation.binary (a := n) (b := 1)
      · exact .variable (by simp [lookup,momentEnv])
      · exact literal_run _ 1 _ (by norm_num [wordLimit])
      · simp only [binary,checked,nSafe,ite_true]
    · simp [assign,momentEnv]
  · apply Derivation.seqNext (next := momentEnv lo len (i+1) (n+1) nextCount nextTotal)
    · apply Derivation.assign (value := i+1)
      · apply Derivation.paren
        apply Derivation.binary (a := i) (b := 1)
        · exact .variable (by simp [lookup,momentEnv])
        · exact literal_run _ 1 _ (by norm_num [wordLimit])
        · simp only [binary,checked,iSafe,ite_true]
      · simp [assign,momentEnv]
    · exact .seqNil

theorem moment_loop_run (fuel lo len i : Nat) (loLower : 2 ≤ lo)
    (lenUpper : len ≤ 1024) (rangeUpper : lo+len ≤ 10000001)
    (remaining : i+fuel=len) :
    Derivation (.statement
      (momentEnv lo len i (lo+i) (trueCount lo i) (trueMoment lo i)) momentWhile
      (.continuing (momentEnv lo len len (lo+len) (trueCount lo len) (trueMoment lo len)))) := by
  induction fuel generalizing i with
  | zero =>
    have same : i=len := by omega
    subst i
    apply Derivation.whileDone
    simpa only [Nat.lt_irrefl,ite_false] using
      moment_condition_run lo len len (lo+len) (trueCount lo len) (trueMoment lo len)
  | succ fuel ih =>
    have iLess : i<len := by omega
    have numberBound : lo+i ≤ 10000000 := by omega
    have countBound : trueCount lo i ≤ 1024 :=
      (trueCount_le_length lo i).trans (by omega)
    have totalBound : trueMoment lo i ≤ 1024*10000001 :=
      (trueMoment_le_length_mul lo i).trans (Nat.mul_le_mul (by omega) (by omega))
    apply Derivation.whileNext (test := 1)
      (next := momentEnv lo len (i+1) (lo+(i+1))
        (trueCount lo (i+1)) (trueMoment lo (i+1)))
    · simpa only [iLess,ite_true] using
        moment_condition_run lo len i (lo+i) (trueCount lo i) (trueMoment lo i)
    · decide
    · have step := moment_body_run lo len i (lo+i) (trueCount lo i) (trueMoment lo i)
        (by omega) numberBound (by unfold wordLimit; omega) (by unfold wordLimit; omega)
        (by unfold wordLimit; omega) (by unfold wordLimit; omega)
      simpa only [trueCount_succ,trueMoment_succ,Nat.add_assoc] using step
    · exact ih (i+1) (by omega)

theorem moment_call (lo len : Nat) (loLower : 2 ≤ lo) (lenLower : 1 ≤ len)
    (lenUpper : len ≤ 1024) (rangeUpper : lo+len ≤ 10000001) :
    Derivation (.function "prime_block_moment" [lo,len]
      (trueCount lo len * packingUnit + trueMoment lo len)) := by
  let output := trueCount lo len * packingUnit + trueMoment lo len
  have loUpper : lo ≤ 10000000 := by omega
  have outputSafe : output < wordLimit := by
    simpa only [packedSummary_count_moment lo len loLower,wordLimit] using
      packedSummary_lt_u64 loLower rangeUpper lenUpper
  have tail : Derivation (.sequence
      (momentEnv lo len len (lo+len) (trueCount lo len) (trueMoment lo len))
      [.returnValue (some (.paren (.binary .add
        (.paren (.binary .mul (.variable "count")
          (.literal (.integer 100000000000000 "ULL")))) (.variable "total"))))]
      (.returned output)) := by
    apply Derivation.seqReturn
    apply Derivation.returnValue
    apply Derivation.paren
    apply Derivation.binary (a := trueCount lo len * packingUnit) (b := trueMoment lo len)
    · apply Derivation.paren
      apply Derivation.binary (a := trueCount lo len) (b := packingUnit)
      · exact .variable (by simp [lookup,momentEnv])
      · exact literal_run _ packingUnit _ (by norm_num [packingUnit,wordLimit])
      · simp only [binary,checked,if_pos (by dsimp [output] at outputSafe; omega :
          trueCount lo len * packingUnit < wordLimit)]
    · exact .variable (by simp [lookup,momentEnv])
    · change checked output = some output
      simp only [checked,outputSafe,ite_true]
  apply Derivation.function (f := ButheRepair.MomentPV.prime_block_moment_ast)
  · rfl
  · rfl
  · rfl
  · rfl
  · change Derivation (.statement [("lo",lo),("len",len)] (.block _) (.returned output))
    apply Derivation.block (result := .returned output)
    apply Derivation.seqNext (next := [("lo",lo),("len",len)])
    · apply Derivation.ifZero
      apply Derivation.binary (a := lo) (b := 2)
      · exact .variable (by simp [lookup])
      · exact literal_run _ 2 _ (by norm_num [wordLimit])
      · simp only [binary,if_neg (by omega : ¬lo<2)]
    · apply Derivation.seqNext (next := [("lo",lo),("len",len)])
      · apply Derivation.ifZero
        apply Derivation.binary (a := lo) (b := 10000000)
        · exact .variable (by simp [lookup])
        · exact literal_run _ 10000000 _ (by norm_num [wordLimit])
        · simp only [binary,if_neg (by omega : ¬10000000<lo)]
      · apply Derivation.seqNext (next := [("lo",lo),("len",len)])
        · apply Derivation.ifZero
          apply Derivation.binary (a := len) (b := 0)
          · exact .variable (by simp [lookup])
          · exact literal_run _ 0 _ (by norm_num [wordLimit])
          · simp only [binary,if_neg (by omega : len≠0)]
        · apply Derivation.seqNext (next := [("lo",lo),("len",len)])
          · apply Derivation.ifZero
            apply Derivation.binary (a := len) (b := 1024)
            · exact .variable (by simp [lookup])
            · exact literal_run _ 1024 _ (by norm_num [wordLimit])
            · simp only [binary,if_neg (by omega : ¬1024<len)]
          · apply Derivation.seqNext (next := [("lo",lo),("len",len)])
            · apply Derivation.ifZero
              apply Derivation.binary (a := len) (b := 10000001-lo)
              · exact .variable (by simp [lookup])
              · apply Derivation.paren
                apply Derivation.binary (a := 10000001) (b := lo)
                · exact literal_run _ 10000001 _ (by norm_num [wordLimit])
                · exact .variable (by simp [lookup])
                · simp only [binary,if_pos (by omega : lo≤10000001)]
              · simp only [binary,if_neg (by omega : ¬10000001-lo<len)]
            · apply Derivation.seqNext (next := [("i",0),("lo",lo),("len",len)])
              · exact .declare (literal_run _ 0 _ (by norm_num [wordLimit]))
              · apply Derivation.seqNext
                  (next := [("n",lo),("i",0),("lo",lo),("len",len)])
                · exact .declare (.variable (by simp [lookup]))
                · apply Derivation.seqNext
                    (next := [("count",0),("n",lo),("i",0),("lo",lo),("len",len)])
                  · exact .declare (literal_run _ 0 _ (by norm_num [wordLimit]))
                  · apply Derivation.seqNext (next := momentEnv lo len 0 lo 0 0)
                    · exact .declare (literal_run _ 0 _ (by norm_num [wordLimit]))
                    · apply Derivation.seqNext
                      · simpa only [momentWhile,momentBody,momentCondition,momentPrimeCondition,momentPrimeBody,
                          trueCount,trueMoment,Finset.sum_range_zero,Nat.add_zero]
                          using moment_loop_run len lo len 0 loLower lenUpper rangeUpper (by omega)
                      · exact tail
  · change checked output = some output
    simp only [checked,outputSafe,ite_true]

#print axioms moment_loop_run
#print axioms moment_call
end ButheRepair.MomentPV.Execution
