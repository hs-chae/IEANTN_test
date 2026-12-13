import LCMClosure.StoredCover

namespace LCMClosure.StoreLog
open BinaryLCM Arm64 HOLBridge.SiteMemory HOLBridge.StatePorts
open LCMClosure.NativeStore (tick)
set_option maxRecDepth 12000

/-- Preserve an arbitrary original history when selecting the native successor. -/
noncomputable def carry (s : Reference.State) (h : History E) : NativeFields (History E) :=
  Classical.choose (show ∃ t, graph false ⟨dm (Reference.realize s),h⟩ t from
    ⟨_,(graph_iff false (Reference.realize s) h _).mpr rfl⟩)

theorem native (s : Reference.State) (h : History E) :
    graph false ⟨dm (Reference.realize s),h⟩ (carry s h) := Classical.choose_spec _

theorem carry_fields (s : Reference.State) (h : History E) :
    (carry s h).arch = (NativeStore.result s).arch ∧
    (carry s h).history = .inl (access false (ea (Reference.realize s))) :: h := by
  have actual := (graph_iff false (Reference.realize s) h _).mp (native s h)
  have plain := (graph_iff false (Reference.realize s) ([] : History Unit) _).mp (NativeStore.result_native s)
  rw [actual,plain]
  exact ⟨rfl,rfl⟩

noncomputable def update (s : Reference.State) (h : History E) : History E :=
  if s.pc = site 34 then (carry s h).history else h

noncomputable def step (s : Reference.State × History E) : Option (Reference.State × History E) :=
  (tick s.1).map fun u => (u,update s.1 s.2)

inductive Returns : (Reference.State × History E) → (Reference.State × History E) → Prop where
  | here {start : Reference.State × History E} (hr : start.1.pc = 0x410020#64) : Returns start start
  | next {start s t : Reference.State × History E} (live : start.1.pc ≠ 0x410020#64) (edge : step start = some s)
      (tail : Returns s t) : Returns start t

def record (w : BinaryLCM.Store) : Sum HOLBridge.DeepMind.Access E := .inl (access false w.1)

private theorem local_step (p : CpuProgram Unit Unit) : Reference.LiveAgreement tick := by
  intro f d active rep writable valid image
  let i : Fin 41 := ⟨f.pc,active⟩
  have same : ∀ j : Fin 41, FreshTransfer.dmInstr j = instruction j := by decide +kernel
  rw [←same i]
  apply NativeStore.edge p i d rep.pc (rep.pc ▸ image.words i) (rep.pc ▸ image.exec i)
  intro st
  have hh : f.pc=34 := st
  obtain ⟨k,hk⟩ := valid (f.x4 + (f.x0 <<< 3),f.x11) (by simp [Fast.emit,hh])
  have grant := writable (f.x4 + (f.x0 <<< 3),f.x11) (by simp [Fast.emit,hh])
  exact ⟨k,(show d.regs.regs 4#5 + (d.regs.regs 0#5 <<< 3) = slot k by rw [rep.x4,rep.x0]; exact hk),hk ▸ grant⟩

private theorem emitted (d : Cpu) (f : Fast) (live : f.pc < 41) (rep : Represents d f) (h : History E) :
    update (Reference.project d) h = (f.emit.toList.map record).reverse ++ h := by
  have guard : (Reference.project d).pc = site f.pc := rep.pc
  by_cases atStore : f.pc=34
  · rw [update,ite_eq_left (guard.trans (congrArg site atStore)),(carry_fields _ h).2]
    have addr : ea (Reference.realize (Reference.project d)) = f.x4+(f.x0<<<3) := by
      change d.regs.regs 4#5 + (d.regs.regs 0#5 <<< 3) = _
      rw [rep.x4,rep.x0]
    simp [Fast.emit,atStore,record,addr]
  · have excludes : ∀ j : Fin 41, site j = site 34 → j.val=34 := by decide +kernel
    have no : (Reference.project d).pc ≠ site 34 := fun eq =>
      atStore (excludes ⟨f.pc,live⟩ (guard.symm.trans eq))
    simp [update,no,Fast.emit,atStore]

private theorem trace_returns (p : CpuProgram Unit Unit) {f g : Fast} {writes : List BinaryLCM.Store}
    (tr : Trace f writes g) (last : g.pc=41) (valid : ∀ w ∈ writes, ∃ i : Fin 512, w.1 = slot i)
    (d : Cpu) (rep : Represents d f) (layout : Layout d.mem) (image : Reference.CodeImage d.mem)
    (h : History E) :
    ∃ t : Cpu, Returns (Reference.project d,h) (Reference.project t,(writes.map record).reverse ++ h) ∧
      Represents t g ∧ t.mem = writes.foldl applyStore d.mem := by
  induction tr generalizing d h with
  | done =>
    have loc : (Reference.project d).pc = 0x410020#64 := by change d.pc = _; rw [rep.pc,last]; rfl
    exact ⟨d,.here loc,rep,rfl⟩
  | @step f g ws active _ ih =>
    have ve := fun w hw => valid w (List.mem_append_left ws hw)
    obtain ⟨writable,nextLayout⟩ := layout_emit layout f.emit ve
    obtain ⟨u,_,unique,hu,_,mem⟩ := model_step active.1 rep layout writable
    let i : Fin 41 := ⟨f.pc,active.1⟩
    have fetch : program.fetchMem d.mem d.pc = some (instruction f.pc) := rep.pc ▸ layout.fetch i
    have eq := unique _ (Step.exec rep.running fetch (noSvc i))
    have raw := local_step p f d active.1 rep writable ve image
    rw [eq] at raw
    have live : (Reference.project d).pc ≠ 0x410020#64 := by
      have hsites : ∀ j : Fin 41, site j ≠ 0x410020#64 := by decide +kernel
      exact fun eq => hsites i (rep.pc.symm.trans eq)
    obtain ⟨t,path,ht,frame⟩ := ih last (fun w hw => valid w (List.mem_append_right _ hw)) u hu
      (mem ▸ nextLayout) (mem ▸ Reference.codeImage_emit image f.emit ve) (update (Reference.project d) h)
    have e : step (Reference.project d,h) = some (Reference.project u,update (Reference.project d) h) := by
      simp only [step,raw,Option.map_some]
    refine ⟨t,.next live e ?_,ht,?_⟩
    · simpa only [List.map_append,List.reverse_append,List.append_assoc,emitted d f active.1 rep h] using path
    · simpa only [mem,List.foldl_append] using frame

/-- A single first-return run over any preexisting history issues exactly the
    454 native store accesses, in source order, at their distinct output slots. -/
theorem complete (p : CpuProgram Unit Unit) (a : Reference.State) (valid : Reference.ValidEntry a) (h : History E) :
    ∃ t, Returns (a,h) (t,((sequentialStores reference).map record).reverse ++ h) ∧
      t.pc = 0x410020#64 ∧ Reference.readback t = reference := by
  let d := Reference.realize a
  have v := Reference.valid_realize valid
  obtain ⟨f,rep,layout,tr,slots⟩ := valid_trace v
  obtain ⟨t,path,rt,mem⟩ := trace_returns p tr rfl slots d rep layout (Reference.codeImage_entry v) h
  have count : t.regs.regs 0 = 454#64 := rt.x0
  have result := BinaryLCM.readback_eq count mem
  exact ⟨Reference.project t,by simpa only [d,Reference.project_realize] using path,
    rt.pc,(Reference.readback_project t).trans result⟩

end LCMClosure.StoreLog

namespace LCMClosure.StoreLog
open BinaryLCM Arm64 HOLBridge.SiteMemory

theorem Returns.forget {a t : Reference.State × History E} (walk : Returns a t) :
    Reference.FirstReturn NativeStore.tick t.1 (some a.1) := by
  induction walk with
  | here hr => exact .here hr
  | @next a u t live hop _ ih =>
    apply Reference.FirstReturn.step _ live
    obtain ⟨r,eq,val⟩ := Option.map_eq_some_iff.mp hop
    have first := congrArg Prod.fst val
    change r = u.1 at first
    rw [eq,first]
    exact ih

private theorem same_first {a : Option Reference.State} {s : Reference.State}
    (one : Reference.FirstReturn NativeStore.tick s a) :
    ∀ {t}, Reference.FirstReturn NativeStore.tick t a → t=s := by
  induction one with
  | here pc =>
    intro t two
    cases two with
    | here => rfl
    | step _ live _ => exact (live pc).elim
  | step a live next ih =>
    intro t two
    cases two with
    | here pc => exact (live pc).elim
    | step _ _ rest => exact ih rest

/-- One native-event history and one returned state, for all real inputs and all
    previous histories. The witness is read at its physical write and retained
    by the same completed execution. -/
theorem history_and_cover (p : CpuProgram Unit Unit) (a : Reference.State) (valid : Reference.ValidEntry a)
    (h : History E) :
    ∃ t, Returns (a,h) (t,((sequentialStores reference).map record).reverse ++ h) ∧
      (((sequentialStores reference).map (record (E:=E))).length = 454) ∧
      ∀ {x : ℝ}, 3273 ≤ x → x < 89693 →
        ∃ (i : Fin FreshA64.Application.expected.length) (before after : Reference.State),
          Prefix NativeStore.tick a before ∧ before.pc = 0x400088 ∧ NativeStore.tick before = some after ∧
          (NativeStore.result before).history = [.inl (access false (slot i.val))] ∧
          let q := (after.mem.read64 (slot i.val)).toNat
          q ∈ Reference.readback t ∧ Nat.Prime q ∧ x < q ∧ (q : ℝ) < x+x/125 := by
  obtain ⟨t,walk,_,_⟩ := complete p a valid h
  obtain ⟨u,raw,cover⟩ := NativeStore.stored_cover p a valid
  have eq := same_first walk.forget raw
  subst u
  exact ⟨t,walk,by simp only [sequentialStores,List.length_map,List.length_zipIdx]; decide +kernel,cover⟩

end LCMClosure.StoreLog
