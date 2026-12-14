import GuardReadback
import EveryByte

namespace LCMClosure.GuardMemory
open Arm64 BinaryLCM FreshTransfer RoundFourteen
open RoundEight.SourceReturn
set_option maxRecDepth 65536

/-- The Linux memory agrees with the returned translation-level byte memory on the
    same original first return that supplied the chronological division operands. -/
theorem readback (p : Program) (a t : Reference.State) (valid : Reference.ValidEntry a)
    {f tr} (post : Reference.Post AslClosure.tick a t)
    (walk : RoundSix.First p (linux a) f tr) (counts : OriginalCensus (linux a) f tr) :
    guardWords (observe 0 (RoundSeven.tags tr))=Reference.readback t := by
  rw [transmitted_readback counts]
  have memory := complete_memory p a valid post walk
  unfold originalReadback Reference.readback
  rw [post.count,counts.returned.2.1]
  apply List.map_congr_left
  intro j _
  have slot : (FreshA64.Application.slot j).toBitVec=BinaryLCM.slot j := by
    simp only [BinaryLCM.slot,FreshA64.Application.slot,Nat.toUInt64,UInt64.ofNat_add]
    rfl
  rw [memory,slot]
  apply congrArg BitVec.toNat
  simp only [archMem,Reference.Memory.read64,Reference.Memory.loadLE,Mem.read64,BitVec.add_assoc,
    BitVec.add_zero,BitVec.reduceAdd]
  have empty (b : BitVec 8) : 0#0 ++ b=b := BitVec.append_of_zero_width 0#0 b rfl
  simp [empty]

theorem first (p : Program) (a : Reference.State) (valid : Reference.ValidEntry a) :
    ∃ t f tr, Reference.Post AslClosure.tick a t ∧ RoundSix.First p (linux a) f tr ∧
      OriginalCensus (linux a) f tr ∧ t.mem=archMem f ∧
      guardWords (observe 0 (RoundSeven.tags tr))=Reference.readback t := by
  obtain ⟨t,_,post,_,_,_,_⟩ := AslClosure.Ports.Pages.first_returns a valid
  obtain ⟨entry,grant⟩ := admitted a valid
  obtain ⟨f,tr,walk,count,_⟩ := exact_return p (linux a) entry rfl grant
  exact ⟨t,f,tr,post,walk,count,complete_memory p a valid post walk,readback p a t valid post walk count⟩

/-- A single witness list is simultaneously recovered from the divide instructions
    and read from the bytes of the source walker's first-returned state. -/
theorem cover (p : Program) (a : Reference.State) (valid : Reference.ValidEntry a) :
    ∃ t f tr, Reference.Post AslClosure.tick a t ∧ RoundSix.First p (linux a) f tr ∧
      t.mem=archMem f ∧ ∀ x : ℝ, 3273≤x → x<89693 →
        ∃ q ∈ Reference.readback t, q ∈ guardWords (observe 0 (RoundSeven.tags tr)) ∧
          Nat.Prime q ∧ x<q ∧ (q:ℝ)<x+x/125 := by
  obtain ⟨t,f,tr,post,walk,count,memory,same⟩ := first p a valid
  refine ⟨t,f,tr,post,walk,memory,?_⟩
  intro x lo hi
  obtain ⟨q,mem,h⟩ := guard_cover count lo hi
  exact ⟨q,same ▸ mem,mem,h⟩

/-- Altering the first retained numerator changes the recovered output for every
    admitted caller, even if all instruction sites and all other records agree. -/
def changeFirst : List Nat → List Nat
  | [] => []
  | q :: rest => (q+1)::rest

theorem altered (p : Program) (a t : Reference.State) (valid : Reference.ValidEntry a)
    {f tr} (post : Reference.Post AslClosure.tick a t)
    (walk : RoundSix.First p (linux a) f tr) (counts : OriginalCensus (linux a) f tr) :
    changeFirst (guardWords (observe 0 (RoundSeven.tags tr)))≠Reference.readback t := by
  rw [readback p a t valid post walk counts]
  have len : (Reference.readback t).length=454 := by
    unfold Reference.readback
    rw [List.length_map,List.length_range,post.count]
    rfl
  cases h : Reference.readback t with
  | nil => simp [h] at len
  | cons x xs => simp [changeFirst]

theorem historical (p : Program) (a : Reference.State) (valid : Reference.ValidEntry a)
    (hd : Dusart2018.v1.proposition_5_4) (n : Nat) (hn : 10712529≤n) : ISAConsumer.HistoricalBound n := by
  obtain ⟨t,_,_,_,_,_,witness⟩ := cover p a valid
  have finite : BinaryLCM.FiniteCover := by
    intro x lo hi
    obtain ⟨q,_,_,prime,below,above⟩ := witness x lo hi
    exact ⟨q,prime,below,above⟩
  obtain ⟨m,bound,gain⟩ := BinaryLCM.quantitative_of_finite finite hd n hn
  refine ⟨m,?_,bound,gain⟩
  by_contra! hz
  obtain rfl : m=0 := by omega
  simp only [ArithmeticFunction.map_zero,Nat.cast_zero] at gain
  exact (not_lt_of_ge (by positivity)) gain

end LCMClosure.GuardMemory
