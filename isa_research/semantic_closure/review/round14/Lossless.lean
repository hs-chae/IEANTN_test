import Codec
import ExactReturn

namespace RoundFourteen
open Arm64 FreshTransfer

private theorem lengths (prior : Option Event) (xs : List Event) :
    (expand xs).length + (tally prior xs).candidates = xs.length + (tally prior xs).tests := by
  induction xs generalizing prior with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨site,n,d⟩ := e
    specialize ih (some ⟨site,n,d⟩)
    cases site <;> by_cases two : d==2 <;>
      simp only [expand,List.flatMap_cons,restore,lead,two,Bool.false_eq_true,ite_true,ite_false,
        List.length_append,List.length_cons,List.length_nil,List.append_nil,tally,increment,Totals.plus] at ih ⊢ <;> omega

private theorem preservations (xs : List Event) (a b : Option Event) :
    (tally a (pack xs)).tests = (tally b xs).tests ∧
    (tally a (pack xs)).candidates = (tally b xs).candidates := by
  induction xs generalizing a b with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    have step (x : Event) (xs : List Event) : pack (x::xs) = if keep x then x::pack xs else pack xs := by
      simp only [pack,List.filter_cons]
    rw [step]
    obtain ⟨s,n,d⟩ := e
    cases s with
    | bound => simpa [keep,tally,increment,Totals.plus] using ih (some ⟨.bound,n,d⟩) (some ⟨.bound,n,d⟩)
    | test => simp [keep,tally,increment,Totals.plus,(ih (some ⟨.test,n,d⟩) (some ⟨.test,n,d⟩)).1,
                  (ih (some ⟨.test,n,d⟩) (some ⟨.test,n,d⟩)).2]
    | guard =>
      split
      · simpa [tally,increment,Totals.plus] using ih (some ⟨.guard,n,d⟩) (some ⟨.guard,n,d⟩)
      · simpa [tally,increment,Totals.plus] using ih a (some ⟨.guard,n,d⟩)

/-- The shorter list retains every remainder-test operand. Its expansion
    recovers the complete original UDIV operand stream using only copies. -/
theorem lossless {s f : State} {tr : List Effect} (c : OriginalCensus s f tr) :
    let l := observe 0 (RoundSeven.tags tr)
    (pack l).length=92340 ∧ expand (pack l)=l ∧
      (pack l).filter (fun e => e.site == .test)=l.filter (fun e => e.site == .test) := by
  dsimp only
  have inv := rows_codec FreshA64.Application.checked_rows
  change expand (pack schedule)=schedule at inv
  rw [←c.ordered] at inv
  have size := lengths none (pack (observe 0 (RoundSeven.tags tr)))
  obtain ⟨t,k⟩ := preservations (observe 0 (RoundSeven.tags tr)) none none
  rw [inv,t,k,c.counts,c.divisions] at size
  refine ⟨by change 179993+3779=_+91432 at size; omega,inv,?_⟩
  unfold pack
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  obtain ⟨site,n,d⟩ := e
  cases site <;> rfl

/-- Every admitted original first-return trace has this exact lossless encoding. -/
theorem encoded_first (p : Program) (s : State) (entry : FreshA64.Application.Entry (project s))
    (run : s.status=.Running) (grants : Grants s.mem) {f tr} (first : RoundSix.First p s f tr) :
    let l := observe 0 (RoundSeven.tags tr)
    (pack l).length=92340 ∧ expand (pack l)=l ∧
    (pack l).filter (fun e => e.site == .test)=l.filter (fun e => e.site == .test) ∧
    ∀ item ∈ RoundSeven.receipt, item ∈ RoundSeven.index tr := by
  obtain ⟨g,es,_,c,unique⟩ := exact_return p s entry run grants
  obtain ⟨rfl,rfl⟩ := unique _ _ first
  obtain ⟨size,restored,tests⟩ := lossless c
  exact ⟨size,restored,tests,c.receipt⟩

#print axioms encoded_first

end RoundFourteen
