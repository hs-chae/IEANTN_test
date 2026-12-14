import Decoder
import Std.Data.HashSet.Lemmas
namespace RoundSeven
open Arm64 FreshTransfer LCMClosure LCMClosure.TrialArithmetic
open FreshA64.Application (expected stop)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem suffix_auth {p s a pre} (prior : DivisionTrace.Before p s a pre) {f tr}
    (path : Auth p s f tr) (hit : f.pc=stop.toBitVec) :
    ∃ tail, tr=pre++tail ∧ Auth p a f tail := by
  induction prior generalizing tr with
  | refl => exact ⟨tr,rfl,path⟩
  | next live forced _ ih =>
    cases path with
    | refl => exact (live hit).elim
    | step _ _ _ _ _ _ edge following =>
      obtain rfl := (forced _).mp edge
      obtain ⟨tail,eq,left⟩ := ih following
      exact ⟨tail,by rw [eq,List.append_assoc],left⟩

private theorem keep (pre tail : List Token) (e : Record) (mem : e∈scan tail) :
    e∈scan (pre++tail) := by
  induction pre with
  | nil => exact mem
  | cons x pre ih => cases x with
    | pc => exact List.mem_append_right _ ih
    | div => exact ih

theorem seen {p s f tr H n d} {h : HOLBridge.DirectBranch.History H}
    (path : Auth p s f tr) (hit : f.pc=stop.toBitVec) (visit : Retired p s f tr h n d) :
    (BitVec.ofNat 64 n,BitVec.ofNat 64 d,false) ∈ scan (tags tr) := by
  obtain ⟨a,pre,_,prior,atSite,_,fall,_,_⟩ := visit
  obtain ⟨tail,eq,suffix⟩ := suffix_auth prior path hit
  obtain ⟨extra,w⟩ := local_word suffix atSite.pc hit
  rw [eq,tags,List.filterMap_append]
  apply keep
  change _∈scan (tags tail)
  rw [w,fall,atSite.numerator,atSite.denominator]
  simp [scan,window]

def failedPair (e : Record) : Option (Nat×Nat) :=
  if e.2.2 then none else some (e.1.toNat,e.2.1.toNat)

def index (tr : List Effect) : Std.HashSet (Nat×Nat) :=
  Std.HashSet.ofList ((scan (tags tr)).filterMap failedPair)

/-- This checker only looks up the indexed branch decisions. In particular its denominator
    loop performs no arithmetic remainder test against the candidate. -/
def accepts (observed : Std.HashSet (Nat×Nat)) (n : Nat) : Bool :=
  decide (2≤n) && (List.range (n.sqrt+1)).all fun d => decide (d<2 ∨ (n,d)∈observed)

theorem mem_index {tr n d} : (n,d)∈index tr ↔ ∃ a b : BitVec 64,
    (a,b,false)∈scan (tags tr) ∧ a.toNat=n ∧ b.toNat=d := by
  change (n,d)∈Std.HashSet.ofList _ ↔ _
  rw [Std.HashSet.mem_ofList,List.contains_iff_mem,List.mem_filterMap]
  constructor
  · rintro ⟨⟨a,b,f⟩,mem,h⟩
    cases f <;> simp [failedPair] at h
    exact ⟨_,_,mem,h⟩
  · rintro ⟨a,b,mem,rfl,rfl⟩
    exact ⟨_,mem,rfl⟩

/-- Universal soundness under a mapped original image, even for hypothetical callers,
    overwritten data, arbitrary scratch registers and rejected candidates. -/
theorem recognized_prime {p s f tr} (path : Auth p s f tr) (hit : f.pc=stop.toBitVec) {n}
    (yes : accepts (index tr) n=true) : Nat.Prime n := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at yes
  refine Nat.prime_def_le_sqrt.mpr ⟨yes.1,?_⟩
  intro d two small exposes
  have observed := (yes.2 d (by omega)).resolve_left (by omega)
  obtain ⟨a,b,mem,rfl,rfl⟩ := mem_index.mp observed
  have proved := scan_sound path hit _ mem
  change false=decide (b.toNat ∣ a.toNat) at proved
  rw [decide_eq_true exposes] at proved
  contradiction

theorem evidence {p s f tr H n} {h : HOLBridge.DirectBranch.History H}
    (path : Auth p s f tr) (hit : f.pc=stop.toBitVec) (cert : BranchCertificate p s f tr h n) :
    accepts (index tr) n=true := by
  obtain ⟨size,bounded,every⟩ := cert
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  refine ⟨size,?_⟩
  intro d range
  by_cases low : d<2
  · exact .inl low
  · have sq : d*d≤n := Nat.le_sqrt.mp (by omega)
    have dz : d<2^64 := by nlinarith
    exact .inr (mem_index.mpr ⟨_,_,seen path hit (every d (by omega) sq),Nat.mod_eq_of_lt bounded,Nat.mod_eq_of_lt dz⟩)

theorem actual (p : Program) (s : State) (entry : FreshA64.Application.Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, RoundSix.First p s f tr ∧ (∀ u es, RoundSix.First p s u es → u=f ∧ es=tr) ∧
      ∀ {x : ℝ},3273≤x → x<89693 → ∃ i : Fin 454,
        let n := (f.mem.read64 (FreshA64.Application.slot i.val).toBitVec).toNat
        accepts (index tr) n=true ∧ Nat.Prime n ∧ x<n ∧ (n:ℝ)<x+x/125 := by
  obtain ⟨f,tr,first,out,only,visits⟩ := same_trace p s ([] : HOLBridge.DirectBranch.History Unit) entry running grants
  have path := authenticated_first p s entry running grants first
  refine ⟨f,tr,first,only,?_⟩
  intro x lo hi
  have edges : RoundSix.gaps 3273 89693 expected=true := by decide +kernel
  obtain ⟨q,mem,below,above⟩ := RoundSix.selectGap edges lo hi
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem mem
  let i : Fin expected.length := ⟨j,hj⟩
  let idx : Fin 454 := ⟨j,by simpa only [FreshA64.Application.expected_length] using hj⟩
  have value : (f.mem.read64 (FreshA64.Application.slot idx.val).toBitVec).toNat=q :=
    (out.2.2.2 idx).trans ((getElem!_pos expected j hj).trans eq)
  have cert : BranchCertificate p s f tr ([] : HOLBridge.DirectBranch.History Unit) q := by
    rw [←eq]
    exact ⟨(RoundSix.checked_trial i).2.2,
      (RoundSix.checked_trial i).2.1 ▸ expected[j].toUInt64.toNat_lt,visits i⟩
  have yes := evidence path out.1 cert
  exact ⟨idx,by simpa only [value] using And.intro yes ⟨recognized_prime path out.1 yes,below,above⟩⟩

#print axioms actual
#print axioms recognized_prime
end RoundSeven
