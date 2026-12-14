import SourceReturn

namespace RoundEight.SourceReturn
open Arm64 BinaryLCM
open BinaryLCM.Reference
open AslClosure.Ports
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

/-- A candidate implementation which returns an externally supplied final state in one step. -/
def shortcut (final : Reference.State) : Tick := fun _ => some final

private theorem genuine_first (a : Reference.State) (valid : Reference.ValidEntry a) :
    ∃ next, AslClosure.tick a=some next ∧ next.pc=0x400004#64 := by
  let c := realize a
  have live := valid_realize valid
  have pc : c.pc=BinaryLCM.site 0 := live.pc
  have word : c.mem.read32 c.pc=loadedWord 0 := by
    rw [pc]
    exact (live.code 0).trans (Reference.initialWords 0)
  have allowed : c.mem.canExec c.pc 4=true := pc ▸ live.execute 0
  have edge := LCMClosure.reference_edge 0 c pc word allowed (by simp)
  rw [show Reference.project c=a from project_realize _] at edge
  refine ⟨_,edge,?_⟩
  change c.pc+4=0x400004#64
  rw [pc]
  decide

/-- The genuine and one-step candidate have exactly the same final full source state,
    not merely the same prime sum. Even the postcondition with a first-return field holds
    for the candidate's own tick. The raw first successor distinguishes them. -/
theorem return_contract_collision (a : Reference.State) (valid : Reference.ValidEntry a) :
    ∃ f, Post AslClosure.tick a f ∧ Post (shortcut f) a f ∧ Reference.readback f=BinaryLCM.reference ∧
       shortcut f a=some f ∧ AslClosure.tick a≠some f := by
  obtain ⟨f,_,post,_,_,_,readback⟩ := Pages.first_returns a valid
  have off : a.pc≠0x410020#64 := valid.pc ▸ (by decide)
  have jump : FirstReturn (shortcut f) f (some a) := .step a off (.here post.pc)
  obtain ⟨next,edge,loc⟩ := genuine_first a valid
  refine ⟨f,post,⟨jump,post.pc,post.count,post.abi,post.memory,post.readable⟩,readback,rfl,?_⟩
  rw [edge]
  intro eq
  obtain rfl := Option.some.inj eq
  exact (by decide : 0x400004#64≠0x410020#64) (loc.symm.trans post.pc)

/-- The actual source readbacks selected by the page and original first returns supply
    the finite part of the historical LCM bound. -/
theorem historical (p : Program) (a : Reference.State) (valid : Reference.ValidEntry a)
    (dusart : Dusart2018.v1.proposition_5_4) {n : Nat} (large : 10712529≤n) : ISAConsumer.HistoricalBound n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,cover⟩ := matched_cover p a valid
  have finite : BinaryLCM.FiniteCover := by
    intro x lo hi
    obtain ⟨q,_,prime,left,right⟩ := cover x lo hi
    exact ⟨q,prime,left,right⟩
  obtain ⟨m,below,gain⟩ := BinaryLCM.quantitative_of_finite finite dusart n large
  refine ⟨m,?_,below,gain⟩
  by_contra! zero
  obtain rfl : m=0 := by omega
  simp only [ArithmeticFunction.map_zero,Nat.cast_zero] at gain
  exact (not_lt_of_ge (by positivity)) gain

#print axioms return_contract_collision
#print axioms historical
end RoundEight.SourceReturn
