import RowPartition

namespace RoundFourteen
open FreshA64 FreshA64.Application
set_option maxRecDepth 65536

def keep (e : Event) : Bool :=
  match e.site with
  | .guard => !(condHolds 9 (subFlags e.denominator (quotient e.numerator e.denominator)))
  | _ => true

def pack (xs : List Event) := xs.filter keep

def lead (n d : Word) : List Event := if d == 2 then [] else [⟨.guard,n,d⟩]

def restore (e : Event) : List Event :=
  match e.site with
  | .test => lead e.numerator e.denominator ++ [e]
  | _ => [e]

/-- This decoder uses operand copying and equality with 2. It needs no division. -/
def expand (xs : List Event) := xs.flatMap restore

private theorem test_head (n d : Word) (xs : List Event) :
    expand (pack (⟨.test,n,d⟩::xs))=lead n d ++ ⟨.test,n,d⟩::expand (pack xs) := by
  simp only [expand,pack,List.filter_cons,keep,ite_true,List.flatMap_cons,restore,
    List.append_assoc,List.singleton_append]

private theorem guard_skip (n d : Word) (xs : List Event)
    (h : again n d=true) :
    expand (pack (⟨.guard,n,d+1⟩::xs))=expand (pack xs) := by
  unfold again at h
  simp only [expand,pack,List.filter_cons,keep,h,Bool.not_true,Bool.false_eq_true,ite_false]

private theorem guard_keep (n d : Word) (h : ¬again n d=true) :
    expand (pack [⟨.guard,n,d+1⟩])=[⟨.guard,n,d+1⟩] := by
  unfold again at h
  have f := Bool.eq_false_iff.mpr h
  simp only [expand,pack,List.filter_cons,List.filter_nil,keep,f,Bool.not_false,ite_true,
    List.flatMap_cons,restore,List.flatMap_nil,List.append_nil]

private theorem trial_codec (k d : Nat) (n : Word) (two : 2≤d) (bound : d+k<2^64) (b : Bool)
    (h : trial k n d.toUInt64=some b) :
    expand (pack (trialLog k n d.toUInt64)) =
      lead n d.toUInt64 ++ trialLog k n d.toUInt64 := by
  induction k generalizing d with
  | zero => contradiction
  | succ k ih =>
    have next : (d+1).toUInt64=d.toUInt64+1 := by simp [Nat.toUInt64,UInt64.ofNat_add]
    have neq : (d+1).toUInt64 ≠ 2 := by
      intro eq
      have eq' := congrArg UInt64.toNat eq
      rw [show (d+1).toUInt64.toNat=d+1 from UInt64.toNat_ofNat_of_lt' (by change d+1<2^64; omega)] at eq'
      change d+1=2 at eq'
      omega
    by_cases hz : remainder n d.toUInt64 == 0
    · simp only [trialLog,hz,ite_true,test_head]
      rfl
    · by_cases ag : again n d.toUInt64
      · simp only [trial,hz,Bool.false_eq_true,ite_false,ag,ite_true] at h
        have sub := ih (d+1) (by omega) (by omega) (next ▸ h)
        have tail : lead n (d.toUInt64+1)=[⟨.guard,n,d.toUInt64+1⟩] := by
          have nonzero : ¬ d.toUInt64+1=2 := next ▸ neq
          simp only [lead,beq_iff_eq,nonzero,ite_false]
        rw [next,tail] at sub
        simp only [trialLog,hz,Bool.false_eq_true,ite_false,ag,ite_true,test_head,guard_skip _ _ _ ag,sub,
          List.singleton_append]
      · simp only [trialLog,hz,Bool.false_eq_true,ite_false,ag,test_head,guard_keep _ _ ag]

private theorem recombine (a c : List Event)
    (ha : expand (pack a)=a) (hc : expand (pack c)=c) : expand (pack (a++c))=a++c := by
  simpa [expand,pack] using congrArg₂ List.append ha hc

private theorem desc_codec (k : Nat) (lo n p : Word) (h : descend k lo n=some p) :
    expand (pack (descLog k lo n))=descLog k lo n := by
  induction k generalizing n with
  | zero => contradiction
  | succ k ih =>
    by_cases sm : small n
    · simp [descLog,sm,expand,pack]
    · cases ht : trial 310 n 2 with
      | none => simp [descend,sm,ht] at h
      | some b =>
        have tc := trial_codec 310 2 n (by decide) (by decide) b ht
        change expand (pack (trialLog 310 n 2))=trialLog 310 n 2 at tc
        cases b with
        | true => simpa [descLog,sm,ht] using tc
        | false =>
          by_cases go : above (n-1) lo
          · simp [descend,sm,ht,go] at h
            simpa [descLog,sm,ht,go] using recombine _ _ tc (ih _ h)
          · simp [descend,sm,ht,go] at h

theorem rows_codec {j lo ps} (rows : Rows j lo ps) : expand (pack (rowsLog lo ps))=rowsLog lo ps := by
  have row {a p} (h : Accept a p) : expand (pack (rowLog a))=rowLog a := by
    let e : Event := ⟨.bound,0xffffffffffffffff+a*126,125⟩
    exact recombine [e] _ (by rfl) (desc_codec _ _ _ _ h.2.2.2)
  induction rows with
  | last _ a _ => simpa [rowsLog] using row a
  | more _ a _ _ _ ih => exact recombine _ _ (row a) ih

end RoundFourteen
