/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheMomentRelational
import ButheBooleanPrimeMath
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.MomentPV.Execution
open GoldbachDirect
open ButheRepair.BooleanPrimeMath

def primeEnv (n p : Nat) : Env := [("p",p),("n",n)]
def primeCondition : Expr := .binary .le (.variable "p")
  (.paren (.binary .div (.variable "n") (.variable "p")))
def divisibleCondition : Expr := .binary .eq
  (.paren (.binary .mod (.variable "n") (.variable "p"))) (.literal (.integer 0 "ULL"))
def primeBody : Stmt := .block [
  .ite divisibleCondition (.block [.returnValue (some (.literal (.integer 0 "ULL")))]) none,
  .assign (.variable "p") (.paren (.binary .add (.variable "p")
    (.literal (.integer 1 "ULL"))))]
def primeWhile : Stmt := .whileLoop primeCondition primeBody

theorem literal_run (env : Env) (n : Nat) (suffix : String) (safe : n < wordLimit) :
    Derivation (.expression env (.literal (.integer n suffix)) n) := by
  exact .literal (by simp only [checked,safe,ite_true])

theorem prime_condition_run (n p : Nat) (positive : 0 < p) :
    Derivation (.expression (primeEnv n p) primeCondition (if p ≤ n/p then 1 else 0)) := by
  apply Derivation.binary (a := p) (b := n/p)
  · exact .variable (by simp [lookup,primeEnv])
  · apply Derivation.paren
    apply Derivation.binary (a := n) (b := p)
    · exact .variable (by simp [lookup,primeEnv])
    · exact .variable (by simp [lookup,primeEnv])
    · simp [binary,Nat.ne_of_gt positive]
  · rfl

theorem divisible_condition_run (n p : Nat) (positive : 0 < p) :
    Derivation (.expression (primeEnv n p) divisibleCondition (if n%p=0 then 1 else 0)) := by
  apply Derivation.binary (a := n%p) (b := 0)
  · apply Derivation.paren
    apply Derivation.binary (a := n) (b := p)
    · exact .variable (by simp [lookup,primeEnv])
    · exact .variable (by simp [lookup,primeEnv])
    · simp [binary,Nat.ne_of_gt positive]
  · exact literal_run _ 0 _ (by norm_num [wordLimit])
  · rfl

theorem prime_body_return (n p : Nat) (positive : 0 < p) (divides : n%p=0) :
    Derivation (.statement (primeEnv n p) primeBody (.returned 0)) := by
  change Derivation (.statement (primeEnv n p) (.block _) (.returned 0))
  apply Derivation.block (result := .returned 0)
  apply Derivation.seqReturn
  apply Derivation.ifTrue (value := 1)
  · simpa only [divides,ite_true] using divisible_condition_run n p positive
  · decide
  · apply Derivation.block (result := .returned 0)
    apply Derivation.seqReturn
    apply Derivation.returnValue
    exact literal_run _ 0 _ (by norm_num [wordLimit])

theorem prime_body_next (n p : Nat) (positive : 0 < p) (notDivides : n%p≠0)
    (safe : p+1 < wordLimit) :
    Derivation (.statement (primeEnv n p) primeBody (.continuing (primeEnv n (p+1)))) := by
  change Derivation (.statement (primeEnv n p) (.block _)
    (closeScope (primeEnv n p) (.continuing (primeEnv n (p+1)))))
  apply Derivation.block
  apply Derivation.seqNext (next := primeEnv n p)
  · apply Derivation.ifZero
    simpa only [notDivides,ite_false] using divisible_condition_run n p positive
  · apply Derivation.seqNext (next := primeEnv n (p+1))
    · apply Derivation.assign (value := p+1)
      · apply Derivation.paren
        apply Derivation.binary (a := p) (b := 1)
        · exact .variable (by simp [lookup,primeEnv])
        · exact literal_run _ 1 _ (by norm_num [wordLimit])
        · simp only [binary,checked,safe,ite_true]
      · simp [assign,primeEnv]
    · exact .seqNil

def primeFlowValue : Flow → Nat
  | .returned value => value
  | .continuing _ => 1

theorem prime_loop_run (fuel n p : Nat) (nBound : n ≤ 10000000)
    (pPositive : 0 < p) (pBound : p ≤ n+1) (budget : n+1 ≤ fuel+p) :
    ∃ result, Derivation (.statement (primeEnv n p) primeWhile result) ∧
      primeFlowValue result = primeLoop (fuel+1) n p := by
  induction fuel generalizing p with
  | zero =>
    have guard : ¬p ≤ n/p := by
      have quotient := Nat.div_le_self n p
      omega
    refine ⟨.continuing (primeEnv n p),?_,?_⟩
    · apply Derivation.whileDone
      simpa only [guard,ite_false] using prime_condition_run n p pPositive
    · simp only [primeFlowValue,primeLoop,guard,ite_false]
  | succ fuel ih =>
    by_cases guard : p ≤ n/p
    · by_cases divides : n%p=0
      · refine ⟨.returned 0,?_,?_⟩
        · apply Derivation.whileReturn (test := 1)
          · simpa only [guard,ite_true] using prime_condition_run n p pPositive
          · decide
          · exact prime_body_return n p pPositive divides
        · simp only [primeFlowValue,primeLoop,guard,divides,ite_true]
      · have nextBound : p+1 ≤ n+1 := by
          have quotient := Nat.div_le_self n p
          omega
        obtain ⟨result,run,value⟩ := ih (p+1) (by omega) nextBound (by omega)
        refine ⟨result,?_,?_⟩
        · apply Derivation.whileNext (test := 1) (next := primeEnv n (p+1))
          · simpa only [guard,ite_true] using prime_condition_run n p pPositive
          · decide
          · exact prime_body_next n p pPositive divides (by
              unfold wordLimit
              omega)
          · exact run
        · simpa only [primeLoop,guard,divides,ite_true,ite_false] using value
    · refine ⟨.continuing (primeEnv n p),?_,?_⟩
      · apply Derivation.whileDone
        simpa only [guard,ite_false] using prime_condition_run n p pPositive
      · simp only [primeFlowValue,primeLoop,guard,ite_false]

theorem is_prime_call (n : Nat) (nLower : 2 ≤ n) (nUpper : n ≤ 10000000) :
    Derivation (.function "buthe_is_prime" [n] (if Nat.Prime n then 1 else 0)) := by
  have flagCorrect : primeLoop (n+1) n 2 = if Nat.Prime n then 1 else 0 := by
    simpa only [isPrimeValue,if_neg (by omega : ¬n<2)] using isPrimeValue_correct n
  obtain ⟨result,loopRun,value⟩ := prime_loop_run n n 2 nUpper (by omega) (by omega) (by omega)
  rw [flagCorrect] at value
  have tail : Derivation (.sequence (primeEnv n 2)
      [primeWhile,.returnValue (some (.literal (.integer 1 "ULL")))]
      (.returned (if Nat.Prime n then 1 else 0))) := by
    cases result with
    | returned answer =>
      change answer = _ at value
      rw [value] at loopRun
      exact .seqReturn loopRun
    | continuing after =>
      change 1 = _ at value
      rw [←value]
      apply Derivation.seqNext loopRun
      apply Derivation.seqReturn
      apply Derivation.returnValue
      exact literal_run _ 1 _ (by norm_num [wordLimit])
  apply Derivation.function (f := ButheRepair.MomentPV.buthe_is_prime_ast)
  · rfl
  · rfl
  · rfl
  · rfl
  · change Derivation (.statement [("n",n)] (.block _) (.returned _))
    apply Derivation.block (result := .returned (if Nat.Prime n then 1 else 0))
    apply Derivation.seqNext (next := [("n",n)])
    · apply Derivation.ifZero
      apply Derivation.binary (a := n) (b := 2)
      · exact .variable (by simp [lookup])
      · exact literal_run _ 2 _ (by norm_num [wordLimit])
      · simp only [binary,if_neg (by omega : ¬n<2)]
    · apply Derivation.seqNext (next := primeEnv n 2)
      · exact .declare (literal_run _ 2 _ (by norm_num [wordLimit]))
      · exact tail
  · split <;> norm_num [checked,wordLimit]

#print axioms prime_loop_run
#print axioms is_prime_call
end ButheRepair.MomentPV.Execution
