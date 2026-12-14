import Transcript
namespace RoundSeven
open Arm64 FreshTransfer FreshA64.Application
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- These are trial divisors; testing their primality never tests the candidate's primality. -/
def required (n : Nat) := (List.range (n.sqrt+1)).filter fun d => decide (Nat.Prime d)
def receipt := expected.flatMap fun q => (required q).map (q,·)
def sparse (observed : Std.HashSet (Nat×Nat)) (n : Nat) : Bool :=
  decide (2≤n) && (required n).all fun d => decide ((n,d)∈observed)

theorem required_iff {n d : Nat} : d ∈ required n ↔ d*d≤n ∧ Nat.Prime d := by
  simp [required,Nat.le_sqrt]

theorem receipt_length : receipt.length=15244 := by decide +kernel

theorem receipt_distinct : receipt.Nodup := by
  have ds (q : Nat) : (required q).Nodup := List.Nodup.filter _ List.nodup_range
  have qs : expected.Nodup := by decide +kernel
  apply List.nodup_flatMap.mpr
  refine ⟨fun q _ => (ds q).map (fun _ _ eq => congrArg Prod.snd eq),?_⟩
  apply qs.imp
  intro q z neq x hx hz
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hz
  exact neq (congrArg Prod.fst eq).symm

theorem sparse_prime {p s f tr} (path : Auth p s f tr) (hit : f.pc=stop.toBitVec)
    {n : Nat} (yes : sparse (index tr) n=true) : Nat.Prime n := by
  simp only [sparse,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
  refine Nat.prime_def_le_sqrt.mpr ⟨yes.1,?_⟩
  intro m two high divides
  obtain ⟨d,prime,dm⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
  have small := Nat.le_of_dvd (by omega : 0<m) dm
  obtain ⟨a,b,mem,rfl,rfl⟩ := mem_index.mp
    (yes.2 d (required_iff.mpr ⟨Nat.le_sqrt.mp (le_trans small high),prime⟩))
  have observed := scan_sound path hit _ mem
  change false=decide (b.toNat ∣ a.toNat) at observed
  rw [decide_eq_true (dvd_trans dm divides)] at observed
  contradiction

private theorem sparse_of_all {tr : List Effect} {n : Nat} (h : accepts (index tr) n=true) :
    sparse (index tr) n=true := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  simp only [sparse,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro d need
  obtain ⟨sq,prime⟩ := required_iff.mp need
  exact (h.2 d (by have := Nat.le_sqrt.mpr sq; omega)).resolve_left (Nat.not_lt.mpr prime.two_le)

/-- Every one of the fixed 15,244 distinct candidate/prime-divisor pairs is read from an
    authentic original chronological window on the same first return. -/
theorem receipt_observed (p : Program) (s : Arm64.State) (entry : Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, RoundSix.First p s f tr ∧ (∀ u es, RoundSix.First p s u es → u=f ∧ es=tr) ∧
      ∀ e ∈ receipt, e ∈ index tr := by
  obtain ⟨f,tr,first,out,only,visits⟩ := LCMClosure.TrialArithmetic.same_trace p s
    ([] : HOLBridge.DirectBranch.History Unit) entry running grants
  have path := authenticated_first p s entry running grants first
  refine ⟨f,tr,first,only,?_⟩
  rintro ⟨q,d⟩ mem
  obtain ⟨v,vin,tail⟩ := List.mem_flatMap.mp mem
  obtain ⟨z,din,eq⟩ := List.mem_map.mp tail
  cases eq
  obtain ⟨sq,prime⟩ := required_iff.mp din
  obtain ⟨j,hj,atj⟩ := List.getElem_of_mem vin
  let i : Fin expected.length := ⟨j,hj⟩
  have qsmall := (RoundSix.checked_trial i).2.1 ▸ expected[j].toUInt64.toNat_lt
  have visit := visits i d prime.two_le (atj ▸ sq)
  have actual := seen path out.1 visit
  have nlt : q<2^64 := atj ▸ qsmall
  have dlt : d<2^64 := by nlinarith
  rw [show expected[i.val]=q from atj] at actual
  exact mem_index.mpr ⟨_,_,actual,Nat.mod_eq_of_lt nlt,Nat.mod_eq_of_lt dlt⟩

theorem sparse_cover (p : Program) (s : Arm64.State) (entry : Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, RoundSix.First p s f tr ∧ (∀ u es, RoundSix.First p s u es → u=f ∧ es=tr) ∧
      ∀ {x : ℝ},3273≤x → x<89693 → ∃ i : Fin 454,
        let n := (f.mem.read64 (slot i.val).toBitVec).toNat
        sparse (index tr) n=true ∧ Nat.Prime n ∧ x<n ∧ (n:ℝ)<x+x/125 := by
  obtain ⟨f,tr,first,only,all⟩ := actual p s entry running grants
  have path := authenticated_first p s entry running grants first
  have hit : f.pc=stop.toBitVec := by
    have firstEnd {a b tr} (h : RoundSix.First p a b tr) : b.pc=stop.toBitVec := by
      induction h with
      | here _ endPc => exact endPc
      | next _ _ _ ih => exact ih
    exact firstEnd first
  refine ⟨f,tr,first,only,?_⟩
  intro x lo hi
  obtain ⟨i,checked,_,below,above⟩ := all lo hi
  have yes := sparse_of_all checked
  exact ⟨i,yes,sparse_prime path hit yes,below,above⟩

end RoundSeven
