import Lossless

namespace RoundFourteen
open FreshA64 FreshA64.Application

def guardValue (e : Event) : Option Nat :=
  match e.site with
  | .guard => some e.numerator.toNat
  | _ => none

def guardWords (l : List Event) := (pack l).filterMap guardValue

private theorem guardWords_append (a b : List Event) :
    guardWords (a++b)=guardWords a++guardWords b := by simp [guardWords,pack]
private theorem ignore_test (n d : Word) (es : List Event) :
    guardWords (⟨.test,n,d⟩::es)=guardWords es := by
  simp only [guardWords,pack,List.filter_cons,keep,ite_true,List.filterMap_cons,guardValue]
private theorem record_guard (n d : Word) (es : List Event) :
    guardWords (⟨.guard,n,d+1⟩::es)=
      if again n d then guardWords es else n.toNat :: guardWords es := by
  by_cases h : again n d <;> unfold again at h <;>
    simp [guardWords,pack,List.filter_cons,keep,guardValue,again,h]

private theorem trial_words (k : Nat) (n d : Word) (b : Bool) (h : trial k n d=some b) :
    guardWords (trialLog k n d) = if b then [n.toNat] else [] := by
  induction k generalizing d with
  | zero => contradiction
  | succ k ih =>
    by_cases hz : remainder n d == 0
    · simp [trial,hz] at h
      obtain rfl : b=false := by simpa using h
      simp only [trialLog,hz,ite_true,ignore_test]
      rfl
    · by_cases ag : again n d
      · simp [trial,hz,ag] at h
        simpa [trialLog,hz,ag,ignore_test,record_guard] using ih (d+1) h
      · simp [trial,hz,ag] at h
        obtain rfl : b=true := by simpa using h
        simp only [trialLog,hz,Bool.false_eq_true,ite_false,ag,ignore_test,record_guard]
        rfl

private def word (p : Word) : List Nat := if small p then [] else [p.toNat]

private theorem desc_words (k : Nat) (lo n p : Word) (h : descend k lo n=some p) :
    guardWords (descLog k lo n)=word p := by
  induction k generalizing n with
  | zero => contradiction
  | succ k ih =>
    by_cases sm : small n
    · simp [descend,sm] at h
      subst p
      simp [descLog,sm,word,guardWords,pack]
    · cases ht : trial 310 n 2 with
      | none => simp [descend,sm,ht] at h
      | some b =>
        have tx := trial_words 310 n 2 b ht
        cases b with
        | true =>
          simp [descend,sm,ht] at h
          subst p; simpa [descLog,sm,ht,word] using tx
        | false =>
          by_cases go : above (n-1) lo
          · simp [descend,sm,ht,go] at h
            simpa [descLog,sm,ht,go,guardWords_append,tx] using ih _ h
          · simp [descend,sm,ht,go] at h

private theorem recovered_rows {j lo ps} (r : Rows j lo ps) :
    guardWords (rowsLog lo ps)=ps.flatMap (fun p => word p.toUInt64) := by
  have one {a p} (ok : Accept a p) : guardWords (rowLog a)=word p := by
    let e : Event := ⟨.bound,0xffffffffffffffff+a*126,125⟩
    change guardWords ([e]++_)=_
    rw [guardWords_append]
    exact desc_words _ _ _ _ ok.2.2.2
  induction r with
  | last _ a _ => simpa [rowsLog] using one a
  | more _ a _ _ _ ih => simp only [rowsLog,List.flatMap_cons,guardWords_append,one a,ih]

theorem transmitted_readback {s f : Arm64.State} {tr : List Arm64.Effect} (c : OriginalCensus s f tr) :
    guardWords (observe 0 (RoundSeven.tags tr))=FreshTransfer.originalReadback f := by
  have checked : expected.flatMap (fun p => word p.toUInt64)=expected := by decide +kernel
  have ret := (FreshTransfer.readback_eq f).symm.trans c.returned.2.2.1.buffer
  rw [c.ordered,ret]
  exact (recovered_rows checked_rows).trans checked

/-- Retained guard operands give one ordered machine witness list for the
    entire real interval. Primality comes from the verified returned cover. -/
theorem guard_cover {s f : Arm64.State} {tr : List Arm64.Effect} (c : OriginalCensus s f tr)
    {x : ℝ} (lo : 3273 ≤ x) (hi : x < 89693) :
    ∃ p ∈ guardWords (observe 0 (RoundSeven.tags tr)),
      Nat.Prime p ∧ x<p ∧ (p:ℝ)<x+x/125 := by
  rw [transmitted_readback c]
  exact (FreshTransfer.output_math c.returned).2.2.2 lo hi

theorem historical (program : Arm64.Program) (s : Arm64.State) (entry : Entry (FreshTransfer.project s))
    (run : s.status=.Running) (grants : FreshTransfer.Grants s.mem)
    (hd : Dusart2018.v1.proposition_5_4) (n : Nat) (hn : 10712529≤n) :
    ISAConsumer.HistoricalBound n := by
  obtain ⟨f,tr,_,c,_⟩ := exact_return program s entry run grants
  have finite : BinaryLCM.FiniteCover := by
    intro x lo hi
    obtain ⟨p,_,prime,below,above⟩ := guard_cover c lo hi
    exact ⟨p,prime,below,above⟩
  obtain ⟨m,lt,gain⟩ := BinaryLCM.quantitative_of_finite finite hd n hn
  refine ⟨m,?_,lt,gain⟩
  by_contra! hz
  obtain rfl : m=0 := by omega
  simp only [ArithmeticFunction.map_zero,Nat.cast_zero] at gain
  exact (not_lt_of_ge (by positivity)) gain

#print axioms historical
#print axioms transmitted_readback
#print axioms guard_cover
end RoundFourteen
