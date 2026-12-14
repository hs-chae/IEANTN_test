import PhysicalWrites

namespace RoundEleven
open Arm64 BinaryLCM Reference LCMClosure
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

private theorem lane (m : Reference.Memory) (a : Address) (k : Fin 8) :
    (m.read64 a).extractLsb' (8*k.val) 8=m.byte (a+BitVec.ofNat 64 k.val) := by
  have word : (realizeMemory m).read64 a=m.read64 a := by rw [←load64_project,project_realizeMemory]
  rw [←word]
  have byte (r : Ram) (i : Fin 8) :
      (r.read64 a).extractLsb' (8*i.val) 8=r.read8 (a+BitVec.ofNat 64 i.val) := by
    fin_cases i <;> simp [Arm64.Mem.read64] <;> bv_decide
  exact byte _ k

private theorem restore_bytes (m : Reference.Memory) (a : Address) (n : Nat) (h : n≤8) :
    m.storeLE a (m.read64 a) n=m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Reference.Memory.storeLE,ih (by omega),lane m a ⟨n,by omega⟩]
    apply Reference.Memory.ext
    · funext x
      by_cases eq : x=a+BitVec.ofNat 64 n <;> simp [Reference.Memory.writeByte,eq]
    · rfl

private theorem stores_already_present (old : Reference.Memory) (w : Store)
    (member : w∈sequentialStores reference) :
    let m := Reference.storeResult old (sequentialStores reference)
    m.write64 w.1 w.2=m := by
  rcases List.mem_map.mp member with ⟨⟨v,i⟩,inList,rfl⟩
  simp only [List.mem_zipIdx_iff_getElem?] at inList
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp inList
  have stored := output_readback (realizeMemory old) reference (by decide +kernel) ⟨i,lt⟩
  rw [←load64_project,project_storeResult,project_realizeMemory,eq] at stored
  change (Reference.storeResult old _).write64 (slot i) (BitVec.ofNat 64 v)=_
  rw [←stored]
  exact restore_bytes _ _ 8 (by decide)

private theorem emit_fixed (ws : List Store) (m : Reference.Memory)
    (keep : ∀ w ∈ ws, m.write64 w.1 w.2=m) : Reference.storeResult m ws=m := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Reference.storeResult (m.write64 w.1 w.2) ws=m
    rw [keep w (by simp)]
    exact ih (fun u hu => keep u (List.mem_cons_of_mem _ hu))

private theorem prefix_fixed {tick : Tick} (agree : LiveAgreement tick)
    {f g : Fast} {ws : List Store} (tr : Trace f ws g) (last : g.pc=41)
    (slots : ∀ w∈ws, ∃ i : Fin 512, w.1=slot i)
    (d : Cpu) (rep : Represents d f) (layout : Layout d.mem) (image : CodeImage d.mem)
    (keep : ∀ w∈ws, (project d).mem.write64 w.1 w.2=(project d).mem)
    (b : Reference.State) (path : Prefix tick (project d) b) : b.mem=(project d).mem := by
  induction tr generalizing d with
  | done =>
    have stop : (project d).pc=0x410020#64 := by change d.pc=_; rw [rep.pc,last]; rfl
    cases path with
    | refl => rfl
    | next live => exact (live stop).elim
  | @step f g ws active _ ih =>
    have ve := fun w hw => slots w (List.mem_append_left ws hw)
    obtain ⟨writable,nextLayout⟩ := layout_emit layout f.emit ve
    obtain ⟨u,_,unique,hu,_,mem⟩ := model_step active.1 rep layout writable
    let i : Fin 41 := ⟨f.pc,active.1⟩
    have fetch : program.fetchMem d.mem d.pc=some (instruction f.pc) := rep.pc ▸ layout.fetch i
    have un := unique _ (Step.exec rep.running fetch (noSvc i))
    have edge := agree f d active.1 rep writable ve image
    rw [un] at edge
    have stable : (project u).mem=(project d).mem := by
      change projectMemory u.mem=_
      rw [mem]
      exact (project_storeResult d.mem f.emit.toList).trans
        (emit_fixed _ _ (fun w hw => keep w (List.mem_append_left _ hw)))
    cases path with
    | refl => rfl
    | next _ e tail =>
      rw [edge] at e
      obtain rfl := Option.some.inj e
      apply Eq.trans _ stable
      apply ih last (fun w hw => slots w (List.mem_append_right _ hw)) u hu (mem ▸ nextLayout)
        (mem ▸ codeImage_emit image f.emit ve) _ tail
      intro w hw
      rw [stable]
      exact keep w (List.mem_append_right _ hw)

theorem every_prefix {tick : Tick} (agree : LiveAgreement tick)
    {a t : Reference.State} (post : Post AslClosure.tick a t) (valid : ValidEntry (reset a t))
    {b : Reference.State} (path : Prefix tick (reset a t) b) : b.mem=t.mem := by
  let d := realize (reset a t)
  have start : project d=reset a t := project_realize _
  have admitted := valid_realize valid
  obtain ⟨f,rep,layout,tr,slots⟩ := valid_trace admitted
  change b.mem=(reset a t).mem
  rw [←start] at path ⊢
  apply prefix_fixed agree tr rfl slots d rep layout (codeImage_entry admitted) _ _ path
  intro w hw
  rw [start]
  change t.mem.write64 w.1 w.2=t.mem
  rw [post.memory]
  exact stores_already_present a.mem w hw

private theorem agree_of_edge {step : Tick} (supplied : Edge step) : Reference.LiveAgreement step := by
  intro f d active rep writable valid image
  let i : Fin 41 := ⟨f.pc,active⟩
  have same : ∀ j : Fin 41, FreshTransfer.dmInstr j = instruction j := by decide +kernel
  rw [←same i]
  apply supplied i d rep.pc (rep.pc ▸ image.words i) (rep.pc ▸ image.exec i)
  intro st
  have hh : f.pc=34 := st
  obtain ⟨k,hk⟩ := valid (f.x4 + (f.x0 <<< 3),f.x11) (by simp [Fast.emit,hh])
  have grant := writable (f.x4 + (f.x0 <<< 3),f.x11) (by simp [Fast.emit,hh])
  exact ⟨k,(show d.regs.regs 4#5 + (d.regs.regs 0#5 <<< 3) = slot k by rw [rep.x4,rep.x0]; exact hk),hk ▸ grant⟩

private theorem extend {tick : Tick} {a b c : Reference.State} (first : Prefix tick a b)
    (live : b.pc≠0x410020#64) (edge : tick b=some c) : Prefix tick a c := by
  induction first with
  | refl => exact .next live edge (.refl _)
  | next hl he _ ih => exact .next hl he (ih live edge)

open HOLBridge HOLBridge.StatePorts RoundEight.SourceReturn

/-- Even a continuous byte-by-byte monitor sees an unchanging memory throughout
    the second call. Nevertheless every concrete output store changes its native history. -/
theorem every_issued_store_preserves_memory (p : Program) (native : CpuProgram Unit Unit)
    (a : Reference.State) (valid : Reference.ValidEntry a) :
    ∃ t f tr, Post AslClosure.tick a t ∧ Reference.ValidEntry (reset a t) ∧
      RoundSix.First p (linux (reset a t)) f tr ∧ archMem f=t.mem ∧
      (∀ item ∈ RoundSeven.receipt, item ∈ RoundSeven.index tr) ∧
      (∀ b, Prefix AslClosure.tick (reset a t) b → b.mem=t.mem) ∧
      (∀ b, Prefix NativeStore.tick (reset a t) b → b.mem=t.mem) ∧
      ∀ (i : Fin FreshA64.Application.expected.length) (h : Physical.History),
        ∃ before after : Reference.State, Prefix NativeStore.tick (reset a t) before ∧
          before.pc=BinaryLCM.site 34 ∧ NativeStore.tick before=some after ∧
          before.mem=t.mem ∧ after.mem=t.mem ∧
          let s : Physical.State := ⟨dm (Reference.realize before),h⟩
          ∃ u, PhysicalStoreSite.native s u ∧
            (∀ R, Physical.interpret (Physical.MemSite.original false) R → ∀ v, R s v ↔ v=u) ∧
            u.arch.bytes=s.arch.bytes ∧
            u.history=Physical.MemSite.event false (BinaryLCM.slot i.val)::h ∧
            DeepMind.storeGraph (BinaryLCM.slot i.val) (BitVec.ofNat 64 FreshA64.Application.expected[i.val])
              before.mem.byte u.arch.bytes := by
  obtain ⟨t,f,tr,post,again,walk,endMem,receipt,issued,_⟩ := issued_without_final_change p native a valid
  have stable := fun {b} (path : Prefix NativeStore.tick (reset a t) b) =>
    every_prefix (agree_of_edge (NativeStore.edge native)) post again path
  refine ⟨t,f,tr,post,again,walk,endMem,receipt,fun b path =>
    every_prefix (agree_of_edge reference_edge) post again path,fun b path => stable path,?_⟩
  intro i h
  obtain ⟨b,c,path,pc,step,u,found,unique,bytes,event,bus⟩ := issued i h
  have before := stable path
  have after := stable (extend path (pc ▸ (by decide : site 34≠0x410020#64)) step)
  refine ⟨b,c,path,pc,step,before,after,u,found,unique,?_,event,bus⟩
  exact bytes.trans (congrArg Reference.Memory.byte (after.trans before.symm))

#print axioms every_issued_store_preserves_memory
end RoundEleven
