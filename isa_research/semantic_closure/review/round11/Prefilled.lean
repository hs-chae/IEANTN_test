import EveryByte
import LCMClosure.PhysicalStoreConsumer

namespace RoundEleven
open Arm64 BinaryLCM
open BinaryLCM.Reference
open RoundEight.SourceReturn
open AslClosure.Ports
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

/-- At each address a sequence of fixed stores either preserves the old byte for all input
    memories, or writes the same byte independently of its previous contents. -/
private def Overwrite (f : Reference.Memory → Reference.Memory) : Prop :=
  (∀ m, (f m).protection=m.protection) ∧
    ∀ x, (∀ m, (f m).byte x=m.byte x) ∨ (∀ m n, (f m).byte x=(f n).byte x)

private theorem overwrite_id : Overwrite id := ⟨fun _ => rfl,fun _ => .inl fun _ => rfl⟩

private theorem overwrite_comp {f g} (a : Overwrite f) (b : Overwrite g) : Overwrite (g ∘ f) := by
  refine ⟨fun m => (b.1 _).trans (a.1 m),?_⟩
  intro x
  rcases b.2 x with keep | set
  · rcases a.2 x with old | fixed
    · exact .inl fun m => (keep _).trans (old m)
    · exact .inr fun m n => (keep _).trans ((fixed m n).trans (keep _).symm)
  · exact .inr fun m n => set _ _

private theorem overwrite_byte (a : Address) (v : BitVec 8) :
    Overwrite (fun m => m.writeByte a v) := by
  refine ⟨fun _ => rfl,?_⟩
  intro x
  by_cases same : x=a
  · exact .inr fun m n => by simp [Reference.Memory.writeByte,same]
  · exact .inl fun m => by simp [Reference.Memory.writeByte,same]

private theorem overwrite_word (a : Address) (v : BitVec 64) (n : Nat) :
    Overwrite (fun m => m.storeLE a v n) := by
  induction n with
  | zero => exact overwrite_id
  | succ n ih => exact overwrite_comp ih (overwrite_byte _ _)

private theorem stores_overwrite (ws : List Store) : Overwrite (fun m => Reference.storeResult m ws) := by
  induction ws with
  | nil => exact overwrite_id
  | cons w ws ih => exact overwrite_comp (overwrite_word _ _ 8) ih

theorem write_twice (m : Reference.Memory) (ws : List Store) :
    Reference.storeResult (Reference.storeResult m ws) ws=Reference.storeResult m ws := by
  let f := fun mem => Reference.storeResult mem ws
  have prop : Overwrite f := stores_overwrite ws
  apply Reference.Memory.ext
  · funext x
    rcases prop.2 x with unchanged | fixed
    · exact unchanged (f m)
    · exact fixed (f m) m
  · exact prop.1 (f m)

def reset (a t : Reference.State) := {a with mem := t.mem}

private theorem access_ext {u v : Reference.Memory} (same : u.protection=v.protection) (mode a n) :
    u.accessible mode a n=v.accessible mode a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Reference.Memory.accessible,same,ih]

private theorem code_below (i : Fin 41) :
    (site i).toNat<0x420008 ∧ (site i+1).toNat<0x420008 ∧
    (site i+1+1).toNat<0x420008 ∧ (site i+1+1+1).toNat<0x420008 := by revert i; decide +kernel

private theorem reset_valid (a t : Reference.State) (valid : Reference.ValidEntry a)
    (perm : t.mem.protection=a.mem.protection)
    (frame : ∀ x : Address, x.toNat<0x420008 ∨ 0x420008+3632≤x.toNat → t.mem.byte x=a.mem.byte x) :
    Reference.ValidEntry (reset a t) := by
  refine ⟨valid.pc,valid.lr,valid.x0,valid.x1,valid.x2,valid.x3,valid.x4,?_,
    fun i => (access_ext perm _ _ _).trans (valid.execute i),
    fun i => (access_ext perm _ _ _).trans (valid.writable i),
    fun i => (access_ext perm _ _ _).trans (valid.readable i)⟩
  intro i
  obtain ⟨a0,a1,a2,a3⟩ := code_below i
  change t.mem.fetch32 (site i)=_
  rw [←valid.code i]
  simp only [Reference.Memory.fetch32,Reference.Memory.loadLE,frame _ (.inl a0),
    frame _ (.inl a1),frame _ (.inl a2),frame _ (.inl a3)]

private theorem unique_return {tick f t a} (one : FirstReturn tick f a) (two : FirstReturn tick t a) : f=t := by
  induction one with
  | here atPC => cases two with
    | here => rfl
    | step _ off => exact (off atPC).elim
  | step s off _ ih => cases two with
    | here atPC => exact (off atPC).elim
    | step _ _ rest => exact ih rest

/-- Restore the entry registers over the first return's actual memory and run the same
    program a second time. Its final complete source and Linux memories equal its input. -/
theorem same_memory_on_second_call (p : Program) (a : Reference.State) (valid : Reference.ValidEntry a) :
    ∃ t u f tr, Post AslClosure.tick a t ∧ Reference.ValidEntry (reset a t) ∧
      Post AslClosure.tick (reset a t) u ∧ RoundSix.First p (linux (reset a t)) f tr ∧
      u.mem=t.mem ∧ archMem f=t.mem ∧
      ∀ item ∈ RoundSeven.receipt, item∈RoundSeven.index tr := by
  obtain ⟨t,_,post,_,_,_,_⟩ := Pages.first_returns a valid
  obtain ⟨other,first,_,_,_,_,_,_,_,prot,frame⟩ := LCMClosure.reference_buffer a valid
  obtain rfl := unique_return post.returns first
  have again := reset_valid a t valid prot frame
  obtain ⟨u,_,later,_,_,_,_⟩ := Pages.first_returns _ again
  obtain ⟨entry,grants⟩ := admitted _ again
  obtain ⟨f,tr,walk,_,_,_,_,pairs⟩ := RoundSeven.visible_receipt p _ entry rfl grants
  have eq := complete_memory p _ again later walk
  have same : u.mem=t.mem := by
    have overwrite := later.memory
    change u.mem=Reference.storeResult t.mem _ at overwrite
    rw [post.memory,write_twice] at overwrite
    exact overwrite.trans post.memory.symm
  exact ⟨t,u,f,tr,post,again,later,walk,same,eq.symm.trans same,pairs⟩

#print axioms same_memory_on_second_call
end RoundEleven
