/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheLogAtanh
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.LogPV.Execution
open GoldbachDirect RHFrontier.FinitePsiPV.Model

theorem sub_run {env : Env} {a b : Expr} {x y : Nat}
    (left : Derivation (.expression env a x)) (right : Derivation (.expression env b y))
    (safe : y ≤ x) : Derivation (.expression env (.binary .sub a b) (x-y)) :=
  .binary left right (if_pos safe)

def scaleEnv (n p k : Nat) : Env := [("exponent",k),("power",p),("n",n)]
def scaleCondition : Expr := .binary .le
  (.paren (.binary .mul (.literal (.integer 2 "ULL")) (.variable "power"))) (.variable "n")
def scaleBody : Stmt := .block [
  .assign (.variable "power") (.paren (.binary .mul (.literal (.integer 2 "ULL"))
    (.variable "power"))),
  .assign (.variable "exponent") (.paren (.binary .add (.variable "exponent")
    (.literal (.integer 1 "ULL"))))]
def scaleWhile : Stmt := .whileLoop scaleCondition scaleBody

theorem scale_condition_run (n p k : Nat) (hN : n ≤ 10000000) (hp : p ≤ n) :
    Derivation (.expression (scaleEnv n p k) scaleCondition (if 2*p ≤ n then 1 else 0)) := by
  apply Derivation.binary (a := 2*p) (b := n)
  · apply Derivation.paren
    exact mul_run (literal_run _ 2 _ (small_word (by decide)))
      (.variable (by simp [lookup,scaleEnv])) (small_word (by omega))
  · exact .variable (by simp [lookup,scaleEnv])
  · rfl

theorem scale_body_run (n p k : Nat) (hN : n ≤ 10000000) (hp : p ≤ n) (hk : k ≤ p) :
    Derivation (.statement (scaleEnv n p k) scaleBody
      (.continuing (scaleEnv n (2*p) (k+1)))) := by
  change Derivation (.statement (scaleEnv n p k) (.block _)
    (closeScope (scaleEnv n p k) (.continuing (scaleEnv n (2*p) (k+1)))))
  apply Derivation.block
  apply Derivation.seqNext (next := scaleEnv n (2*p) k)
  · apply Derivation.assign (value := 2*p)
    · apply Derivation.paren
      exact mul_run (literal_run _ 2 _ (small_word (by decide)))
        (.variable (by simp [lookup,scaleEnv])) (small_word (by omega))
    · simp [assign,scaleEnv]
  · apply Derivation.seqNext (next := scaleEnv n (2*p) (k+1))
    · apply Derivation.assign (value := k+1)
      · apply Derivation.paren
        exact add_run (.variable (by simp [lookup,scaleEnv]))
          (literal_run _ 1 _ (small_word (by decide))) (small_word (by omega))
      · simp [assign,scaleEnv]
    · exact .seqNil

theorem scale_loop_run (fuel n p k : Nat) (hN : n ≤ 10000000) (hp0 : 0 < p)
    (hp : p ≤ n) (hk : k ≤ p) (budget : n < fuel+p) :
    let pe := binaryScale fuel n p k
    Derivation (.statement (scaleEnv n p k) scaleWhile
      (.continuing (scaleEnv n pe.1 pe.2))) := by
  induction fuel generalizing p k with
  | zero => omega
  | succ fuel ih =>
    by_cases guard : 2*p≤n
    · rw [binaryScale,if_pos guard]
      apply Derivation.whileNext (test := 1) (next := scaleEnv n (2*p) (k+1))
      · simpa only [guard,ite_true] using scale_condition_run n p k hN hp
      · decide
      · exact scale_body_run n p k hN hp hk
      · exact ih (2*p) (k+1) (by omega) guard (by omega) (by omega)
    · rw [binaryScale,if_neg guard]
      apply Derivation.whileDone
      simpa only [guard,ite_false] using scale_condition_run n p k hN hp

theorem rounded_argument_bound (n p : Nat) (hp0 : 0 < p) (hp : p ≤ n) (hn : n < 2*p) :
    1000000000*(n-p)/(n+p) ≤ 333333333 := by
  let z := 1000000000*(n-p)/(n+p)
  have ratio : 3*(n-p) ≤ n+p := by omega
  have product : (3*z)*(n+p) ≤ 1000000000*(n+p) := calc
    (3*z)*(n+p) = 3*(z*(n+p)) := by ring
    _ ≤ 3*(1000000000*(n-p)) :=
      Nat.mul_le_mul_left 3 (Nat.div_mul_le_self _ _)
    _ = 1000000000*(3*(n-p)) := by ring
    _ ≤ 1000000000*(n+p) := Nat.mul_le_mul_left _ ratio
  have triple := Nat.le_of_mul_le_mul_right product (by omega : 0<n+p)
  change z≤333333333
  omega

theorem log_call (n : Nat) (hn : 2 ≤ n) (hN : n ≤ 10000000) :
    Derivation (.function "anchor_log_lower" [n] (logLower n)) := by
  let pe := binaryScale (n+1) n 1 0
  let p := pe.1
  let k := pe.2
  let z := 1000000000*(n-p)/(n+p)
  have hs := ButheRepair.LogPV.Math.binaryScale_spec_1e7 n hn hN
  change p=2^k ∧ p≤n ∧ n<2*p ∧ k≤23 at hs
  have hp0 : 0<p := by rw [hs.1]; positivity
  have hz : z≤333333333 := rounded_argument_bound n p hp0 hs.2.1 hs.2.2.1
  have ha := atanhLower_bound 333333333 (by decide)
  have hb : atanhLower z≤28*333333333 :=
    (atanhLower_bound z hz).trans (Nat.mul_le_mul_left 28 hz)
  have prodBound := Nat.mul_le_mul hs.2.2.2 ha
  have safeProd : k*atanhLower 333333333 < wordLimit :=
    small_word (prodBound.trans (by decide))
  have safeSum : k*atanhLower 333333333+atanhLower z < wordLimit :=
    small_word ((Nat.add_le_add prodBound hb).trans (by decide))
  have output : logLower n = k*atanhLower 333333333+atanhLower z := rfl
  rw [output]
  apply Derivation.function (f := ButheRepair.LogPV.anchor_log_lower_ast)
  · rfl
  · rfl
  · rfl
  · rfl
  · change Derivation (.statement [("n",n)] (.block _) (.returned _))
    apply Derivation.block (result := .returned _)
    apply Derivation.seqNext (next := [("power",1),("n",n)])
    · exact .declare (literal_run _ 1 _ (small_word (by decide)))
    · apply Derivation.seqNext (next := scaleEnv n 1 0)
      · exact .declare (literal_run _ 0 _ (small_word (by decide)))
      · apply Derivation.seqNext (next := scaleEnv n p k)
        · exact scale_loop_run (n+1) n 1 0 hN (by decide) (by omega) (by omega) (by omega)
        · apply Derivation.seqNext (next := ("z",z)::scaleEnv n p k)
          · apply Derivation.declare (value := z)
            apply Derivation.paren
            apply div_run
            · apply Derivation.paren
              apply mul_run
              · exact literal_run _ 1000000000 _ (small_word (by decide))
              · apply Derivation.paren
                exact sub_run (.variable (by simp [lookup,scaleEnv]))
                  (.variable (by simp [lookup,scaleEnv])) hs.2.1
              · exact small_word (by omega)
            · apply Derivation.paren
              exact add_run (.variable (by simp [lookup,scaleEnv]))
                (.variable (by simp [lookup,scaleEnv])) (small_word (by omega))
            · omega
          · apply Derivation.seqReturn
            apply Derivation.returnValue
            apply Derivation.paren
            apply add_run
            · apply Derivation.paren
              apply mul_run
              · exact .variable (by simp [lookup,scaleEnv])
              · apply Derivation.exprCall (values := [333333333])
                · exact .argsCons
                    (literal_run _ 333333333 _ (small_word (by decide))) .argsNil
                · exact atanh_call 333333333 (by decide)
              · exact safeProd
            · apply Derivation.exprCall (values := [z])
              · exact .argsCons (.variable (by simp [lookup])) .argsNil
              · exact atanh_call z hz
            · exact safeSum
  · exact if_pos safeSum

#print axioms log_call
end ButheRepair.LogPV.Execution
