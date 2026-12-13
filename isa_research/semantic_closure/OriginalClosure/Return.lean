import OriginalClosure.OriginalRows

namespace OriginalClosure.Return
open Arm64 HOLBridge HOLBridge.DeepMind HOLBridge.StatePorts

abbrev History (E : Type) := List (Sum (BitVec 64 × BitVec 64) E)

def target (a : Arch) (r : BitVec 5) : BitVec 64 := if r = 31 then 0 else a.regs r

def instructionAt (a : Arch) (w : BitVec 32) : Prop :=
  ((a.bytes (a.pc+3) ++ a.bytes (a.pc+2)) ++ a.bytes (a.pc+1) ++ a.bytes (a.pc+0)) = w

theorem image (s : CpuState O V) (w : BitVec 32) :
    instructionAt (dm s) w ↔ s.mem.read32 s.pc = w := Iff.rfl

theorem readTarget (s : CpuState O V) (r : BitVec 5) :
    target (dm s) r = s.readReg64 (Reg.fromZRBits r) := by
  by_cases h : r=31#5 <;> simp [target,dm,Reg.fromZRBits,CpuState.readReg64,h]

def after (s : NativeFields (History E)) (r : BitVec 5) : NativeFields (History E) :=
  { arch := {s.arch with pc := target s.arch r},
    history := .inl (s.arch.pc,target s.arch r) :: s.history }

def graph (s t : NativeFields (History E)) (r : BitVec 5) : Prop :=
  frameGraph (NativeFields (History E)) t.arch.pc (target s.arch r)
    (normalized t) (normalized (after s r))

theorem graph_iff (s t : NativeFields (History E)) (r : BitVec 5) :
    graph s t r ↔ t = after s r := by
  rw [graph,frameGraph_iff]
  constructor
  · rintro ⟨pc,frame⟩
    cases t with | mk a h =>
      cases a
      cases s with | mk b j =>
        cases b
        simp_all [after,normalized]
  · rintro rfl; exact ⟨rfl,rfl⟩

theorem full [VmMeta V] (p : CpuProgram O V) (d u : CpuState O V) (r : BitVec 5)
    (fetch : instructionAt (dm d) (regBranchWord 2 r)) :
    Step p d u ↔ d.status = .Running ∧ u =
      if d.pc.toNat%4=0 ∧ d.mem.canExec d.pc 4=true then
        d.setPC (target (dm d) r) else {d with status := .Halted} := by
  simpa [readTarget] using regBranchStep p d u 2 r ((image d _).mp fetch)

/-- Every related native and DeepMind successor in both directions on the
    admitted fetch domain, including RET XZR, with all five common fields. -/
theorem outcomes [VmMeta V] (p : CpuProgram O V) (s : NativeFields (History E)) (d : CpuState O V)
    (r : BitVec 5) (rel : Related s d) (fetch : instructionAt s.arch (regBranchWord 2 r))
    (running : d.status = .Running) (align : d.pc.toNat%4=0) (exec : d.mem.canExec d.pc 4=true) :
    (∀ t, graph s t r → ∃ u, Step p d u ∧ Related t u) ∧
    (∀ u, Step p d u → ∃ t, graph s t r ∧ Related t u) := by
  have step (u : CpuState O V) : Step p d u ↔ u=d.setPC (target (dm d) r) := by
    simpa [running,align,exec] using full p d u r (rel ▸ fetch)
  have post : Related (after s r) (d.setPC (target (dm d) r)) := by
    change {s.arch with pc := target s.arch r} = _
    rw [show s.arch = dm d from rel]
    rfl
  exact ⟨fun t h => ⟨_,(step _).mpr rfl,(graph_iff _ _ _).mp h ▸ post⟩,
    fun u h => ⟨_,(graph_iff _ _ _).mpr rfl,(step _).mp h ▸ post⟩⟩

theorem events (p : Program) (d u : State) (s t : NativeFields (History E)) (r : BitVec 5)
    (rel : Related s d) (fetch : instructionAt s.arch (regBranchWord 2 r)) (native : graph s t r) :
    t.history = .inl (d.pc,target (dm d) r) :: s.history ∧
    stepEffects p d u = .pc d.pc ::
      (if d.pc.toNat%4=0 ∧ d.mem.canExec d.pc 4=true ∧ d.dit=false then
        [.nonDit [target (dm d) r]] else []) := by
  rw [(graph_iff _ _ _).mp native]
  constructor
  · change .inl (s.arch.pc,target s.arch r) :: s.history = _
    rw [show s.arch = dm d from rel]; rfl
  · simpa [readTarget] using regBranchTrace p d u 2 r ((image d _).mp (rel ▸ fetch))

theorem raw_cell (w : BitVec 32) :
    w &&& 0xfffffc1f#32 = 0xd65f0000#32 ↔ ∃! r, w = regBranchWord 2 r := by
  have fields : ∀ r : BitVec 5, ((regBranchWord 2 r) &&& 0xfffffc1f#32) = 0xd65f0000#32 ∧
      (regBranchWord 2 r).extractLsb' 5 5 = r := by decide +kernel
  constructor
  · intro mask
    have low : w &&& 0xff9ffc1f#32 = 0xd61f0000#32 := by
      have h := congrArg (· &&& 0xff9ffc1f#32) mask
      simpa only [BitVec.and_assoc,show (0xfffffc1f#32 &&& 0xff9ffc1f#32) = 0xff9ffc1f#32 from rfl,
        show (0xd65f0000#32 &&& 0xff9ffc1f#32) = 0xd61f0000#32 from rfl] using h
    have word := (regBranchWord_all w).mp low
    have bits : w.extractLsb' 21 2 = 2 := by
      have h := congrArg (fun x : BitVec 32 => x.extractLsb' 21 2) mask
      simpa only [BitVec.extractLsb'_and,show (0xfffffc1f#32).extractLsb' 21 2 = BitVec.allOnes 2 from rfl,
        BitVec.and_allOnes,show (0xd65f0000#32).extractLsb' 21 2 = 2 from rfl] using h
    rw [bits] at word
    refine ⟨_,word,fun r eq => ?_⟩
    exact ((congrArg (fun x : BitVec 32 => x.extractLsb' 5 5) eq).trans (fields r).2).symm
  · rintro ⟨r,rfl,_⟩; exact (fields r).1

theorem coverage (s : NativeFields (History E)) (seed : CpuState O V) (vm : V)
    (run : seed.status = .Running) :
    ∃ d : CpuState O V, Related s d ∧ d.status = .Running ∧ d.mem.canExec s.arch.pc 4=true := by
  let attrs (_ : BitVec 64) : Option (Perm × V) := some (Perm.rx,vm)
  exact ⟨realize s.arch seed attrs,related_coverage ..,run,rfl⟩

end OriginalClosure.Return

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let ns := `OriginalClosure.Return
  for n in [`raw_cell,`readTarget,`image,`graph_iff,`full,`outcomes,`events,`coverage] do
    let root := ns ++ n
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
