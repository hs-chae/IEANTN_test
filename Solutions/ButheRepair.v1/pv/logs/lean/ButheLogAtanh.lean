/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheLogRelational
import ButheLogMath
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.LogPV.Execution
open GoldbachDirect RHFrontier.FinitePsiPV.Model

theorem small_word {n : Nat} (bound : n ≤ 1000000000000000000) : n < wordLimit :=
  bound.trans_lt (of_decide_eq_true rfl)

theorem literal_run (env : Env) (n : Nat) (suffix : String) (safe : n < wordLimit) :
    Derivation (.expression env (.literal (.integer n suffix)) n) :=
  .literal (if_pos safe)

theorem add_run {env : Env} {a b : Expr} {x y : Nat}
    (left : Derivation (.expression env a x)) (right : Derivation (.expression env b y))
    (safe : x + y < wordLimit) :
    Derivation (.expression env (.binary .add a b) (x + y)) :=
  .binary left right (if_pos safe)

theorem mul_run {env : Env} {a b : Expr} {x y : Nat}
    (left : Derivation (.expression env a x)) (right : Derivation (.expression env b y))
    (safe : x * y < wordLimit) :
    Derivation (.expression env (.binary .mul a b) (x * y)) :=
  .binary left right (if_pos safe)

theorem div_run {env : Env} {a b : Expr} {x y : Nat}
    (left : Derivation (.expression env a x)) (right : Derivation (.expression env b y))
    (positive : 0 < y) :
    Derivation (.expression env (.binary .div a b) (x / y)) :=
  .binary left right (if_neg (Nat.ne_of_gt positive))

def atanhEnv (z term j total : Nat) : Env :=
  [("j",j),("total",total),("term",term),("z",z)]

def atanhCondition : Expr :=
  (.binary .lt (.variable "j") (.literal (.integer 14 "ULL")))
def atanhBody : Stmt :=
  (.block [(.assign (.variable "total") (.paren (.binary .add (.variable "total") (.paren (.binary
  .div (.variable "term") (.paren (.binary .add (.paren (.binary .mul (.literal (.integer 2
  "ULL")) (.variable "j"))) (.literal (.integer 1 "ULL"))))))))), (.assign (.variable "term")
  (.paren (.binary .div (.paren (.binary .mul (.variable "term") (.variable "z"))) (.literal
  (.integer 1000000000 "ULL"))))), (.assign (.variable "term") (.paren (.binary .div (.paren
  (.binary .mul (.variable "term") (.variable "z"))) (.literal (.integer 1000000000 "ULL"))))),
  (.assign (.variable "j") (.paren (.binary .add (.variable "j") (.literal (.integer 1
  "ULL")))))])
def atanhWhile : Stmt := .whileLoop atanhCondition atanhBody

theorem scaled_mul_le (a z : Nat) (hz : z ≤ 1000000000) :
    a * z / 1000000000 ≤ a := by
  calc
    a*z/1000000000 ≤ a*1000000000/1000000000 :=
      Nat.div_le_div_right (Nat.mul_le_mul_left a hz)
    _ = a := Nat.mul_div_cancel a (by decide)

theorem termStep_le (term z : Nat) (hz : z ≤ 1000000000) : termStep z term ≤ term := by
  exact (scaled_mul_le (term*z/1000000000) z hz).trans (scaled_mul_le term z hz)

theorem atanh_condition_run (z term j total : Nat) :
    Derivation (.expression (atanhEnv z term j total) atanhCondition
      (if j < 14 then 1 else 0)) := by
  exact .binary (.variable (by simp [lookup,atanhEnv]))
    (literal_run _ 14 _ (small_word (by decide))) rfl

theorem atanh_body_run (z term j total : Nat) (hz : z ≤ 333333333)
    (ht : term ≤ z) (hj : j < 14) (hs : total ≤ j*z) :
    Derivation (.statement (atanhEnv z term j total) atanhBody
      (.continuing (atanhEnv z (termStep z term) (j+1) (total+term/(2*j+1))))) := by
  let q := term*z/1000000000
  let next := total+term/(2*j+1)
  have hq : q ≤ z := (scaled_mul_le term z (by omega)).trans ht
  have hnext : next ≤ 14*z := by
    have hd := Nat.div_le_self term (2*j+1)
    dsimp [next]
    nlinarith
  have hprod : term*z < wordLimit := small_word
    ((Nat.mul_le_mul (ht.trans hz) hz).trans (by decide))
  have hprodq : q*z < wordLimit := small_word
    ((Nat.mul_le_mul (hq.trans hz) hz).trans (by decide))
  have hsum : next < wordLimit := small_word (by nlinarith)
  change Derivation (.statement (atanhEnv z term j total) (.block _)
    (closeScope (atanhEnv z term j total)
      (.continuing (atanhEnv z (termStep z term) (j+1) next))))
  apply Derivation.block
  apply Derivation.seqNext (next := atanhEnv z term j next)
  · apply Derivation.assign (value := next)
    · apply Derivation.paren
      apply add_run
      · exact .variable (by simp [lookup,atanhEnv,q])
      · apply Derivation.paren
        apply div_run
        · exact .variable (by simp [lookup,atanhEnv,q])
        · apply Derivation.paren
          apply add_run
          · apply Derivation.paren
            apply mul_run
            · exact literal_run _ 2 _ (small_word (by decide))
            · exact .variable (by simp [lookup,atanhEnv,q])
            · exact small_word (by omega)
          · exact literal_run _ 1 _ (small_word (by decide))
          · exact small_word (by omega)
        · omega
      · exact hsum
    · simp [assign,atanhEnv]
  · apply Derivation.seqNext (next := atanhEnv z q j next)
    · apply Derivation.assign (value := q)
      · apply Derivation.paren
        apply div_run
        · apply Derivation.paren
          apply mul_run
          · exact .variable (by simp [lookup,atanhEnv,q])
          · exact .variable (by simp [lookup,atanhEnv,q])
          · exact hprod
        · exact literal_run _ 1000000000 _ (small_word (by decide))
        · decide
      · simp [assign,atanhEnv]
    · apply Derivation.seqNext (next := atanhEnv z (termStep z term) j next)
      · apply Derivation.assign (value := termStep z term)
        · apply Derivation.paren
          apply div_run
          · apply Derivation.paren
            apply mul_run
            · exact .variable (by simp [lookup,atanhEnv,q])
            · exact .variable (by simp [lookup,atanhEnv,q])
            · exact hprodq
          · exact literal_run _ 1000000000 _ (small_word (by decide))
          · decide
        · simp [assign,atanhEnv]
      · apply Derivation.seqNext (next := atanhEnv z (termStep z term) (j+1) next)
        · apply Derivation.assign (value := j+1)
          · apply Derivation.paren
            apply add_run
            · exact .variable (by simp [lookup,atanhEnv,q])
            · exact literal_run _ 1 _ (small_word (by decide))
            · exact small_word (by omega)
          · simp [assign,atanhEnv]
        · exact .seqNil

theorem atanh_loop_run (fuel z term j total : Nat) (hz : z ≤ 333333333)
    (ht : term ≤ z) (budget : j+fuel=14) (hs : total ≤ j*z) :
    ∃ lastTerm lastTotal,
      Derivation (.statement (atanhEnv z term j total) atanhWhile
        (.continuing (atanhEnv z lastTerm 14 lastTotal))) ∧
      2*lastTotal = atanhLoop fuel z term j total ∧ lastTotal ≤ 14*z := by
  induction fuel generalizing term j total with
  | zero =>
    have hj : j=14 := by omega
    subst j
    refine ⟨term,total,?_,rfl,hs⟩
    apply Derivation.whileDone
    simpa using atanh_condition_run z term 14 total
  | succ fuel ih =>
    have hj : j<14 := by omega
    have ht' : termStep z term ≤ z := (termStep_le term z (by omega)).trans ht
    have hs' : total+term/(2*j+1) ≤ (j+1)*z := by
      have hd := Nat.div_le_self term (2*j+1)
      nlinarith
    obtain ⟨lastTerm,lastTotal,run,value,bound⟩ :=
      ih (termStep z term) (j+1) (total+term/(2*j+1)) ht' (by omega) hs'
    refine ⟨lastTerm,lastTotal,?_,?_,bound⟩
    · apply Derivation.whileNext (test := 1)
        (next := atanhEnv z (termStep z term) (j+1) (total+term/(2*j+1)))
      · simpa only [hj,ite_true] using atanh_condition_run z term j total
      · decide
      · exact atanh_body_run z term j total hz ht hj hs
      · exact run
    · simpa only [atanhLoop,termStep] using value

theorem atanhLower_bound (z : Nat) (hz : z ≤ 333333333) : atanhLower z ≤ 28*z := by
  obtain ⟨lastTerm,lastTotal,_,value,bound⟩ :=
    atanh_loop_run 14 z z 0 0 hz (le_refl z) (by decide) (by omega)
  change 2*lastTotal = atanhLower z at value
  omega

theorem atanh_call (z : Nat) (hz : z ≤ 333333333) :
    Derivation (.function "anchor_atanh_lower" [z] (atanhLower z)) := by
  obtain ⟨lastTerm,lastTotal,loopRun,value,bound⟩ :=
    atanh_loop_run 14 z z 0 0 hz (le_refl z) (by decide) (by omega)
  have output : atanhLower z = 2*lastTotal := value.symm
  have safe : 2*lastTotal < wordLimit := small_word (by nlinarith)
  rw [output]
  apply Derivation.function (f := ButheRepair.LogPV.anchor_atanh_lower_ast)
  · rfl
  · rfl
  · rfl
  · rfl
  · change Derivation (.statement [("z",z)] (.block _) (.returned (2*lastTotal)))
    apply Derivation.block (result := .returned (2*lastTotal))
    apply Derivation.seqNext (next := [("term",z),("z",z)])
    · exact .declare (.variable (by simp [lookup]))
    · apply Derivation.seqNext (next := [("total",0),("term",z),("z",z)])
      · exact .declare (literal_run _ 0 _ (small_word (by decide)))
      · apply Derivation.seqNext (next := atanhEnv z z 0 0)
        · exact .declare (literal_run _ 0 _ (small_word (by decide)))
        · apply Derivation.seqNext loopRun
          apply Derivation.seqReturn
          apply Derivation.returnValue
          apply Derivation.paren
          apply mul_run
          · exact literal_run _ 2 _ (small_word (by decide))
          · exact .variable (by simp [lookup,atanhEnv])
          · exact safe
  · exact if_pos safe

#print axioms atanh_call

end ButheRepair.LogPV.Execution
