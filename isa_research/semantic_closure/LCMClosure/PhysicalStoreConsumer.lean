import LCMClosure.PhysicalStoreSite
import LCMClosure.StoredCover

namespace LCMClosure.PhysicalStoreSite
open Arm64 BinaryLCM HOLBridge HOLBridge.Physical HOLBridge.StatePorts

theorem image_site : BinaryLCM.site 34=0x400088 ∧ BinaryLCM.loadedWord 34=SiteMemory.raw false ∧
    FreshA64.decode (.ofBitVec (SiteMemory.raw false))=some (.strReg 11 4 0 true) := by decide +kernel

/-- Every output index has a reached original STR on the caller's own path.
    Its entire destination memory is also the unique post-memory of every
    relation satisfying the original HOL formula, for every incoming history. -/
theorem issued (p : CpuProgram Unit Unit) (a : Reference.State) (valid : Reference.ValidEntry a)
    (i : Fin FreshA64.Application.expected.length) (h : Physical.History) :
    ∃ before after : Reference.State, Prefix NativeStore.tick a before ∧ before.pc=BinaryLCM.site 34 ∧
      NativeStore.tick before=some after ∧
      let s : Physical.State := ⟨dm (Reference.realize before),h⟩
      ∃ t, native s t ∧ (∀ R, interpret (MemSite.original false) R → ∀ v, R s v ↔ v=t) ∧
        t.arch.bytes=after.mem.byte ∧
        t.history=MemSite.event false (BinaryLCM.slot i.val)::h ∧
        DeepMind.storeGraph (BinaryLCM.slot i.val) (BitVec.ofNat 64 FreshA64.Application.expected[i.val])
          before.mem.byte t.arch.bytes := by
  obtain ⟨b,c,path,pc,raw,_,_,_,edge,g,bytes,oldEvent,bus,_⟩ := NativeStore.each_write p a valid i
  let d := Reference.realize b
  have fetched : d.mem.read32 d.pc = SiteMemory.raw false := by
    have f := Reference.load32_project d.mem d.pc
    change (Reference.projectMemory (Reference.realizeMemory b.mem)).fetch32 b.pc = _ at f
    rw [Reference.project_realizeMemory] at f
    exact f.symm.trans raw
  have img := (SiteMemory.raw_image d false).mp fetched
  have aligned : d.pc.toNat%4=0 := by change b.pc.toNat%4=0; rw [pc]; decide
  let s : Physical.State := ⟨dm d,h⟩
  let t : Physical.State := ⟨dm (SiteMemory.success false d),MemSite.event false (SiteMemory.ea d)::h⟩
  have uniq (u : Physical.State) : native s u ↔ u=t :=
    (and_iff_right img).trans ((MemSite.deterministic false d h u).trans (and_iff_right aligned))
  have gpost := (SiteMemory.graph_iff false d ([] : SiteMemory.History Unit) _).mp g
  have post : t.arch.bytes=c.mem.byte := (congrArg (fun v => v.arch.bytes) gpost).symm.trans bytes.symm
  have addr : SiteMemory.ea d=BinaryLCM.slot i.val := by
    rw [gpost] at oldEvent
    exact (DeepMind.Access.store.inj (Sum.inl.inj (List.cons.inj oldEvent).1)).1
  refine ⟨b,c,path,pc.trans image_site.1.symm,edge,t,(uniq _).mpr rfl,?_,post,?_,?_⟩
  · intro R proof u
    exact (original_unique proof s u img).trans (uniq u)
  · exact congrArg (fun v => MemSite.event false v::h) addr
  · rw [post]
    exact bus

/-- An actual eight-byte load from the unique native successor, with no
    permissions or independent architectural fields used in the read. -/
def readWord (t : Physical.State) (address : BitVec 64) :=
  (Reference.realizeMemory ⟨t.arch.bytes,fun _ => none⟩).read64 address

private theorem read_word {t : Physical.State} (prior : BitVec 64 → BitVec 8) (a v : BitVec 64)
    (bus : DeepMind.storeGraph a v prior t.arch.bytes) : readWord t a = v := by
  let m := Reference.realizeMemory ⟨t.arch.bytes,fun _ => none⟩
  have shape := Logic.bus_iff DeepMind.busTypes (DeepMind.laneAddress a) (DeepMind.laneValue v)
  have lanes := ((shape prior t.arch.bytes).mp bus).1
  exact (DeepMind.read64_graph m a v).mp ((shape m.read8 m.read8).mpr ⟨lanes,fun _ _ => rfl⟩)

theorem cover (p : CpuProgram Unit Unit) (a : Reference.State) (valid : Reference.ValidEntry a)
    (h : Physical.History) {x : ℝ} (lo : 3273 ≤ x) (hi : x < 89693) :
    ∃ (i : Fin FreshA64.Application.expected.length) (before : Reference.State) (t : Physical.State),
      Prefix NativeStore.tick a before ∧ before.pc=BinaryLCM.site 34 ∧
      native ⟨dm (Reference.realize before),h⟩ t ∧
      let q := (readWord t (BinaryLCM.slot i.val)).toNat
      Nat.Prime q ∧ x < q ∧ (q : ℝ) < x+x/125 := by
  obtain ⟨q,member,prime,lower,upper⟩ := BinaryLCM.covered_of_returned _ ISAConsumer.expected_checked lo hi
  obtain ⟨idx,bound,equal⟩ := List.getElem_of_mem member
  let i : Fin FreshA64.Application.expected.length := ⟨idx,bound⟩
  obtain ⟨b,c,path,pc,_,t,step,_,_,_,bus⟩ := issued p a valid i h
  have word := read_word _ _ _ bus
  have small : (q : ℝ) < 100000 := by linarith
  have fits : q < 2^64 := (show q < 100000 by exact_mod_cast small).trans (by decide)
  refine ⟨i,b,t,path,pc,step,?_⟩
  rw [word,show FreshA64.Application.expected[i.val]=q from equal,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
  exact ⟨prime,lower,upper⟩

theorem historical (p : CpuProgram Unit Unit) (hd : Dusart2018.v1.proposition_5_4) (n : ℕ)
    (hn : 10712529 ≤ n) : ISAConsumer.HistoricalBound n := by
  have finite : BinaryLCM.FiniteCover := by
    intro x lo hi
    obtain ⟨i,_,t,_,_,_,prime,lower,upper⟩ := cover p _ LanguageReference.initialEntry [] lo hi
    exact ⟨(readWord t (BinaryLCM.slot i.val)).toNat,prime,lower,upper⟩
  obtain ⟨m,bound,gain⟩ := BinaryLCM.quantitative_of_finite finite hd n hn
  refine ⟨m,?_,bound,gain⟩
  by_contra! zero
  have : m=0 := by omega
  subst m
  simp only [ArithmeticFunction.map_zero,Nat.cast_zero] at gain
  exact (not_lt_of_ge (by positivity)) gain

end LCMClosure.PhysicalStoreSite
