import Receipt
namespace RoundSeven
open Arm64 FreshTransfer FreshA64.Application
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

private theorem ct_join {xs ys : List Effect} (hx : ctTrace? xs=some xs) (hy : ctTrace? ys=some ys) :
    ctTrace? (xs++ys)=some (xs++ys) := by
  unfold ctTrace? at *
  rw [List.mapM_append,hx,hy]
  rfl

private theorem ct_instruction (s t : State) (i : Fin 41) :
    ctTrace? (instEffects s t (dmInstr i))=some (instEffects s t (dmInstr i)) := by
  have base : ctTrace? (instEffectsBase s t (dmInstr i))=some (instEffectsBase s t (dmInstr i)) := by
    fin_cases i <;> first | rfl | (simp only [dmInstr,instEffectsBase]; split_ifs <;> rfl)
  unfold instEffects
  split
  · exact base
  · dsimp only
    cases nonDitDataVals s t (dmInstr i) (instEffectsBase s t (dmInstr i)) with
    | nil => exact base
    | cons x xs => exact ct_join base (by rfl)

theorem ct_original {p s f tr} (path : Auth p s f tr) : ctTrace? tr=some tr := by
  induction path with
  | refl => rfl
  | @step i a b _ _ _ _ _ _ fetched _ _ ih =>
    apply ct_join _ ih
    rw [stepEffects,fetched]
    change ctTrace? ([.pc a.pc]++_) = some _
    exact ct_join (by rfl) (ct_instruction a b i)

theorem historical (p : Program) (s : State) (entry : Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem)
    (hd : Dusart2018.v1.proposition_5_4) (n : ℕ) (hn : 10712529≤n) :
    ISAConsumer.HistoricalBound n := by
  obtain ⟨f,tr,first,_,cover⟩ := sparse_cover p s entry running grants
  have path := authenticated_first p s entry running grants first
  have hit : f.pc=stop.toBitVec := by
    have last {a b tr} (walk : RoundSix.First p a b tr) : b.pc=stop.toBitVec := by
      induction walk with
      | here _ yes => exact yes
      | next _ _ _ ih => exact ih
    exact last first
  have finite : BinaryLCM.FiniteCover := by
    intro x lo hi
    obtain ⟨_,checked,_,lower,upper⟩ := cover lo hi
    exact ⟨_,sparse_prime path hit checked,lower,upper⟩
  obtain ⟨m,lt,gain⟩ := BinaryLCM.quantitative_of_finite finite hd n hn
  refine ⟨m,?_,lt,gain⟩
  by_contra! hz
  obtain rfl : m=0 := by omega
  simp only [ArithmeticFunction.map_zero,Nat.cast_zero] at gain
  exact (not_lt_of_ge (by positivity)) gain

/-- The same 15,244 distinct pairs occur in the model's successful, complete
    constant-time observation; the statement quantifies over either input DIT setting. -/
theorem visible_receipt (p : Program) (s : State) (entry : Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem) :
    ∃ f tr, RoundSix.First p s f tr ∧ ctTrace? tr=some tr ∧
      (∀ t es, RoundSix.First p s t es → t=f ∧ es=tr) ∧
      receipt.Nodup ∧ receipt.length=15244 ∧ ∀ item ∈ receipt, item ∈ index tr := by
  obtain ⟨f,tr,first,only,mem⟩ := receipt_observed p s entry running grants
  exact ⟨f,tr,first,ct_original (authenticated_first p s entry running grants first),only,
         receipt_distinct,receipt_length,mem⟩

#print axioms visible_receipt
#print axioms historical
end RoundSeven
