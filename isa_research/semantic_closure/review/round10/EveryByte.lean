import SourceReturn

namespace RoundEight.SourceReturn
open Arm64 BinaryLCM
open BinaryLCM.Reference
open FreshTransfer
open AslClosure.Ports
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

private theorem unique_return {tick f t a} (one : FirstReturn tick f a) (two : FirstReturn tick t a) : f=t := by
  induction one with
  | here atPC =>
    cases two with
    | here => rfl
    | step _ off => exact (off atPC).elim
  | step s off _ ih =>
    cases two with
    | here atPC => exact (off atPC).elim
    | step _ _ rest => exact ih rest

private theorem byte_in_word (m : Arm64.Mem V) (a : BitVec 64) (k : Fin 8) :
    (m.read64 a).extractLsb' (8*k.val) 8=m.read8 (a+BitVec.ofNat 64 k.val) := by
  fin_cases k <;> simp [Arm64.Mem.read64] <;> bv_decide

private theorem same_octet (left : Reference.Memory) (right : Arm64.Mem V) (a : BitVec 64)
    (word : left.read64 a=right.read64 a) (k : Fin 8) :
    left.byte (a+BitVec.ofNat 64 k.val)=right.read8 (a+BitVec.ofNat 64 k.val) := by
  have refWord : (realizeMemory left).read64 a=left.read64 a := by
    rw [←load64_project,project_realizeMemory]
  have eq := congrArg (fun x : BitVec 64 => x.extractLsb' (8*k.val) 8) (refWord.trans word)
  rw [byte_in_word,byte_in_word] at eq
  exact eq

private theorem locations (a : BitVec 64) (lo : 0x420008≤a.toNat) (hi : a.toNat<0x420008+8*454) :
    ∃ i : Fin 454, ∃ k : Fin 8, a=BinaryLCM.slot i.val+BitVec.ofNat 64 k.val := by
  let d := a.toNat-0x420008
  have cap : d/8<454 := by dsimp [d]; omega
  let i : Fin 454 := ⟨d/8,cap⟩
  let k : Fin 8 := ⟨d%8,Nat.mod_lt _ (by decide)⟩
  refine ⟨i,k,?_⟩
  have natural : a.toNat=0x420008+8*i.val+k.val := by dsimp [i,k,d]; omega
  simpa [BinaryLCM.slot,BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) natural

private theorem source_word {a t : Reference.State} (post : Post AslClosure.tick a t)
    (values : Reference.readback t=FreshA64.Application.expected) (i : Fin 454) :
    (t.mem.read64 (BinaryLCM.slot i.val)).toNat=FreshA64.Application.expected[i.val]! := by
  unfold Reference.readback at values
  rw [post.count,show (454#64).toNat=454 by decide] at values
  have hi : i.val<454 := i.isLt
  have eq := congrArg (fun xs : List Nat => xs[i.val]!) values
  have index_ok : i.val<((List.range 454).map (fun j => (t.mem.read64 (BinaryLCM.slot j)).toNat)).length := by simp
  rw [getElem!_pos ((List.range 454).map (fun j => (t.mem.read64 (BinaryLCM.slot j)).toNat)) i.val index_ok,
      List.getElem_map,List.getElem_range] at eq
  exact eq

/-- Reconstruct full memory from the return's readbacks and untouched-address frame. -/
private theorem final_bytes_of_words (p : Program) (a : Reference.State) (valid : Reference.ValidEntry a)
    {t f tr} (post : Post AslClosure.tick a t) (walk : RoundSix.First p (linux a) f tr) :
    ∀ addr, t.mem.byte addr=f.mem.read8 addr := by
  obtain ⟨entry,grants⟩ := admitted _ valid
  obtain ⟨_,_,_,out,only⟩ := RoundSix.canonical p _ entry rfl grants
  obtain ⟨rfl,rfl⟩ := only _ _ walk
  obtain ⟨u,first,values,_,_,_,_,_,_,_,frame⟩ := LCMClosure.reference_buffer a valid
  obtain rfl := unique_return post.returns first
  intro addr
  by_cases outside : addr.toNat<0x420008 ∨ 0x420008+8*454≤addr.toNat
  · exact (frame addr outside).trans ((initial_bytes _ _).symm.trans ((original_frame out).2.2.2 addr outside).symm)
  · push Not at outside
    obtain ⟨i,k,loc⟩ := locations addr outside.1 outside.2
    have srcWord := source_word post values i
    have dstWord := out.2.2.2 i
    have sameAddr : (FreshA64.Application.slot i.val).toBitVec=BinaryLCM.slot i.val := by
      simp only [FreshA64.Application.slot,BinaryLCM.slot,Nat.toUInt64,UInt64.ofNat_add]
      rfl
    rw [sameAddr] at dstWord
    exact loc ▸ same_octet t.mem f.mem _ (BitVec.eq_of_toNat_eq (srcWord.trans dstWord.symm)) k

/-- Data bytes and per-address RWX permission triples visible on both sides. -/
def archMem (s : Arm64.State) : Reference.Memory :=
  ⟨s.mem.read8,fun x => (s.mem.perm x).map projectionProtection⟩

private theorem input_permissions (a : Reference.State) (addr : BitVec 64) :
    (archMem (linux a)).protection addr=a.mem.protection addr := by
  cases h : a.mem.protection addr with
  | none => simp [archMem,linux,Mem.perm,Mem.ofFn,h]
  | some perm => cases perm; simp [archMem,linux,Mem.perm,Mem.ofFn,h,projectionProtection]

private theorem first_trace {p : Program} {s f : Arm64.State} (walk : StepsUntil p (fun x => x.pc=0x410020#64) s f)
    (final : f.pc=0x410020#64) : ∃ tr, RoundSix.First p s f tr := by
  induction walk with
  | refl => exact ⟨[],.here _ final⟩
  | step off edge _ ih => obtain ⟨tr,next⟩ := ih final; exact ⟨_,.next off edge next⟩

private theorem mem_ext {u v : Reference.Memory} (bytes : ∀ a, u.byte a=v.byte a)
    (prot : ∀ a, u.protection a=v.protection a) : u=v := by
  cases u
  cases v
  congr <;> apply funext <;> assumption

/-- Pointwise equality of all 2^64 bytes and all RWX triples, for both original and
    page-projected valid source mappings. Arbitrary initial data and permissions away
    from the caller contract are supported. -/
theorem complete_memory (p : Program) (a : Reference.State) (valid : Reference.ValidEntry a)
    {t f tr} (post : Post AslClosure.tick a t) (walk : RoundSix.First p (linux a) f tr) :
    t.mem=archMem f := by
  apply mem_ext (final_bytes_of_words p a valid post walk)
  obtain ⟨u,first,_,_,_,_,_,_,_,sourceProtection,_⟩ := LCMClosure.reference_buffer a valid
  obtain rfl := unique_return post.returns first
  obtain ⟨entry,grants⟩ := admitted _ valid
  obtain ⟨_,_,_,_,only⟩ := RoundSix.canonical p _ entry rfl grants
  obtain ⟨⟨endState,run,output,_,perms⟩,_⟩ := original_machine_returns p (linux a) entry rfl grants
  obtain ⟨es,asFirst⟩ := first_trace run output.1
  obtain same := (only _ _ walk).1.trans (only _ _ asFirst).1.symm
  subst endState
  intro addr
  exact (congrFun sourceProtection addr).trans ((input_permissions a addr).symm.trans
    (congrArg (Option.map projectionProtection) (congrFun perms addr)).symm)

/-- Genuine Linux returns from the original and page-transformed callers commute with the
    source page substitution, including every final data byte and all access bits. -/
theorem page_commutes (p : Program) (a : Reference.State) (valid : Reference.ValidEntry a) :
    ∃ s f tr t es, Post AslClosure.tick a s ∧ RoundSix.First p (linux a) f tr ∧
      RoundSix.First p (linux (Pages.enter a)) t es ∧ archMem f=s.mem ∧
      archMem t=Pages.withPages (archMem f) := by
  obtain ⟨s,u,h,g,equiv,_,_⟩ := Pages.first_returns a valid
  obtain ⟨entry,map⟩ := admitted _ valid
  obtain ⟨f,tr,left,_,_⟩ := RoundSix.canonical p _ entry rfl map
  have valid' := Pages.entry_valid a valid
  obtain ⟨entry',map'⟩ := admitted _ valid'
  obtain ⟨t,es,right,_,_⟩ := RoundSix.canonical p _ entry' rfl map'
  have aMem := complete_memory p a valid h left
  have bMem := complete_memory p _ valid' g right
  exact ⟨s,f,tr,t,es,h,left,right,aMem.symm,bMem.symm.trans (equiv.trans (congrArg Pages.withPages aMem))⟩

#print axioms complete_memory
#print axioms page_commutes
end RoundEight.SourceReturn
