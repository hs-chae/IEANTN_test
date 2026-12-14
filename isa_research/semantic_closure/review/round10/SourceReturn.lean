import MachineComparison
import LCMClosure.Endpoint
import AslClosure.PageReturn

namespace RoundEight.SourceReturn
open Arm64 FreshTransfer
open AslClosure.Ports
open FreshA64.Application (expected)
open MinimumCover
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Lift an admitted scoped source caller into the original Linux state, preserving its
    architectural bytes, per-byte permission bits, registers, flags and DIT. Linux-private
    metadata and OS state start with their defaults. -/
def linux (a : BinaryLCM.Reference.State) : Arm64.State := {
  os := {}, regs := ⟨a.x⟩, pc := a.pc, sp := a.sp, pstate := BinaryLCM.Reference.realizeFlags a.flags
  vregs := ⟨a.vregs⟩, fpsr := a.fpsr, tpidrEl0 := a.tpidrEl0, dit := a.dit
  mem := Mem.ofFn a.mem.byte fun x => (a.mem.protection x).map fun p => ⟨p.read,p.write,p.execute⟩ }

theorem initial_bytes (a : BinaryLCM.Reference.State) (addr : BitVec 64) :
    (linux a).mem.read8 addr=a.mem.byte addr := rfl

private theorem initial_perm (a : BinaryLCM.Reference.State) (addr : BitVec 64) :
    (linux a).mem.perm addr=(BinaryLCM.Reference.realize a).mem.perm addr := by
  cases h : a.mem.protection addr <;> simp [linux,BinaryLCM.Reference.realize,BinaryLCM.Reference.realizeMemory,
    Mem.ofFn,Mem.perm,h]

private theorem same_access (a : BinaryLCM.Reference.State) (test : Option Perm → Bool) (addr : BitVec 64) (n : Nat) :
    (linux a).mem.allPerm test addr n=(BinaryLCM.Reference.realize a).mem.allPerm test addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih => simp only [Mem.allPerm,initial_perm,ih]

theorem admitted (a : BinaryLCM.Reference.State) (valid : BinaryLCM.Reference.ValidEntry a) :
    FreshA64.Application.Entry (FreshTransfer.project (linux a)) ∧ Grants (linux a).mem := by
  obtain ⟨entry,access⟩ := LCMClosure.represents_entry _ (BinaryLCM.Reference.valid_realize valid)
  exact ⟨entry, ⟨fun i => (same_access a _ _ _).trans (access.code i),
    fun i => (same_access a _ _ _).trans (access.output i)⟩⟩

private theorem reference_expected : BinaryLCM.reference=expected := by decide +kernel

/-- The actual source return provides every prime witness using the original chronological
    checker. This route needs neither the alternative prime list nor its optimality. -/
theorem matched_cover (p : Program) (a : BinaryLCM.Reference.State) (valid : BinaryLCM.Reference.ValidEntry a) :
    ∃ before after f tr, BinaryLCM.Reference.Post AslClosure.tick a before ∧
      BinaryLCM.Reference.Post AslClosure.tick (Pages.enter a) after ∧
      RoundSix.First p (linux (Pages.enter a)) f tr ∧ RoundSeven.Auth p (linux (Pages.enter a)) f tr ∧
      BinaryLCM.Reference.readback before=FreshA64.Application.readback (FreshTransfer.project f) ∧
      BinaryLCM.Reference.readback after=FreshA64.Application.readback (FreshTransfer.project f) ∧
      MinimumCover.Covers (BinaryLCM.Reference.readback after).toFinset := by
  obtain ⟨before,after,first,second,_,outAfter,outBefore⟩ := Pages.first_returns a valid
  obtain ⟨entry,map⟩ := admitted _ (Pages.entry_valid a valid)
  obtain ⟨f,tr,original,_,wins⟩ := RoundSeven.sparse_cover p _ entry rfl map
  obtain ⟨_,_,_,output,unique⟩ := RoundSix.canonical p _ entry rfl map
  obtain ⟨rfl,rfl⟩ := unique _ _ original
  have path := RoundSeven.authenticated_first p _ entry rfl map original
  refine ⟨before,after,f,tr,first,second,original,path,
    outBefore.trans (reference_expected.trans output.2.2.1.buffer.symm),
    outAfter.trans (reference_expected.trans output.2.2.1.buffer.symm),?_⟩
  intro x lo hi
  obtain ⟨i,_,prime,left,right⟩ := wins lo hi
  refine ⟨_,?_,prime,left,right⟩
  rw [outAfter,reference_expected,←returned_pool_eq output]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

/-- Both scoped source first returns and the authenticated original return agree on the
    same 454 output words, for every initial valid source caller with arbitrary data bytes.
    The Linux lift uses the page-mapped caller's actual bytes and access bits. -/
theorem source_original_buffer (p : Program) (a : BinaryLCM.Reference.State) (valid : BinaryLCM.Reference.ValidEntry a) :
    ∃ before after f tr, BinaryLCM.Reference.Post AslClosure.tick a before ∧
      BinaryLCM.Reference.Post AslClosure.tick (Pages.enter a) after ∧
      RoundSix.First p (linux (Pages.enter a)) f tr ∧ RoundSeven.Auth p (linux (Pages.enter a)) f tr ∧
      BinaryLCM.Reference.readback before=FreshA64.Application.readback (FreshTransfer.project f) ∧
      BinaryLCM.Reference.readback after=FreshA64.Application.readback (FreshTransfer.project f) ∧
      MinimumCover.Covers (BinaryLCM.Reference.readback after).toFinset ∧
      (∑ q ∈ (BinaryLCM.Reference.readback after).toFinset, WeightedCover.weight q)=
        (∑ q ∈ WeightedCover.primes.toFinset, WeightedCover.weight q)+31 ∧
      (∀ pair ∈ RoundSeven.receipt, pair ∈ RoundSeven.index tr) := by
  obtain ⟨before,after,first,second,_,outAfter,outBefore⟩ := Pages.first_returns a valid
  obtain ⟨entry,map⟩ := admitted _ (Pages.entry_valid a valid)
  obtain ⟨f,tr,original,path,pairs,_,cover,_,_,_,cost,_⟩ := original_and_optimum p _ entry rfl map
  obtain ⟨_,_,_,output,unique⟩ := RoundSix.canonical p _ entry rfl map
  obtain ⟨rfl,rfl⟩ := unique _ _ original
  have pool : (BinaryLCM.Reference.readback after).toFinset = returnedPool f := by
    rw [outAfter,reference_expected,returned_pool_eq output]
  exact ⟨before,after,f,tr,first,second,original,path,
    outBefore.trans (reference_expected.trans output.2.2.1.buffer.symm),
    outAfter.trans (reference_expected.trans output.2.2.1.buffer.symm),
    pool ▸ cover, pool ▸ cost, pairs⟩

#print axioms source_original_buffer
end RoundEight.SourceReturn
