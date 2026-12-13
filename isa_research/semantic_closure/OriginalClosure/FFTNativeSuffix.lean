import OriginalClosure.FFTFetched

namespace OriginalClosure.FFTNativeSuffix
open Arm64 FreshFP FreshFP.FFTCore SemanticFP FFTWPoly ZeroFreeFFT
open OriginalClosure.FFTApplication
set_option maxRecDepth 131072
set_option maxHeartbeats 4000000

abbrev CPU := CpuState Unit Unit

/-- The scoped read/write stack contains little-endian UInt64 cells. The ELF
    text overlay gives every fetched instruction its actual mapped bytes. -/
def stack (s : S) : Mem Unit :=
  ⟨fun a =>
    let i := (UInt64.ofBitVec a-stackBase).toNat
    (s.mem[i/8]?).map fun w => (some (Perm.rw,()), w.toBitVec.extractLsb' (8*(i%8)) 8)⟩

def embed (s : S) : CPU :=
  {os := (), pc := s.pc.toBitVec, sp := s.x[31]!.toBitVec,
   regs := ⟨fun i => (xr s i.toNat).toBitVec⟩,
   vregs := ⟨fun i => s.hi[i.toNat]!.toBitVec ++ s.lo[i.toNat]!.toBitVec⟩,
   pstate := PState.ofBits4 (BitVec.ofNat 4 s.flags), fpsr := BitVec.ofNat 32 s.fpsr,
   mem := textMemory (stack s)}

def step (s : CPU) : Option CPU := do
  if s.status ≠ .Running then none else
    let i ← (default : CpuProgram Unit Unit).fetchMem s.mem s.pc
    if i = .system false 0 then none else return execInstPure i s

theorem original (p : CpuProgram Unit Unit) (s u : CPU) (ok : step s = some u) :
    ∀ t, Step p s t ↔ t=u := by
  unfold step at ok
  split at ok
  · contradiction
  · rename_i run
    cases fetched : (default : CpuProgram Unit Unit).fetchMem s.mem s.pc with
    | none => simp [fetched] at ok
    | some i =>
      rw [fetched] at ok
      change (if i = .system false 0 then none else some (execInstPure i s)) = some u at ok
      split at ok
      · contradiction
      · rename_i pure
        have fetch : p.fetchMem s.mem s.pc=some i := fetched
        have eq := Option.some.inj ok
        subst u
        exact fun t => HOLBridge.DeepMind.step_of_fetch p s t i (by simpa using run) fetch pure

def run : Nat → CPU → Option CPU
  | 0,s => some s
  | n+1,s => (step s).bind (run n)

inductive Chain (p : CpuProgram Unit Unit) : Nat → CPU → CPU → Prop where
  | done (s) : Chain p 0 s s
  | next {n s t u} (allSteps : ∀ v, Step p s v ↔ v=t) (tail : Chain p n t u) : Chain p (n+1) s u

theorem lift (p : CpuProgram Unit Unit) {n : Nat} {s t : CPU} (h : run n s=some t) : Chain p n s t := by
  induction n generalizing s with
  | zero => cases Option.some.inj h; exact .done _
  | succ n ih =>
    obtain ⟨u,edge,rest⟩ := Option.bind_eq_some_iff.mp h
    exact .next (original p s u edge) (ih rest)

def start : CPU := embed guardEntry
def finish : CPU := (run 5 start).getD start

private theorem ran : run 5 start = some finish := by
  have success : (run 5 start).isSome = true := by decide +kernel
  unfold finish
  cases h : run 5 start with
  | none => simp [h] at success
  | some z => rfl

def coeff (s : CPU) (i : Nat) : Option UInt64 :=
  if i = 0 then some (UInt64.ofBitVec (s.readVReg64 0))
  else
    let a := s.sp + BitVec.ofNat 64 (8+8*i)
    if s.mem.canRead a 8 then some (UInt64.ofBitVec (s.mem.read64 a)) else none

theorem final_pc : finish.pc = 0x210c28#64 ∧ finish.status=.Running ∧ finish.fpsr=16#32 := by
  decide +kernel

theorem returned : (List.range 17).mapM (coeff finish) = some fftwExpected.toList := by decide +kernel

/-- All five original instructions execute continuously from the actual reached
    stack and registers, including both STP Q pairs. All 17 numerical words
    come from the original post-state, with its original memory read grants. -/
theorem result (p : CpuProgram Unit Unit) :
    Path (fetchedStep p start) (FFT.valid vectorLayout sourceTable) 4955 concreteEntry guardEntry ∧
    Chain p 5 (embed guardEntry) finish ∧ finish.pc=0x210c28#64 ∧ finish.fpsr=16#32 ∧
    FFTError.Enclosed (coeff finish) ∧ PolynomialCertificate 16 canonicalReal := by
  have eq := funext (fetched_agrees p start)
  have bound := FFTError.enclosures _ returned
  exact ⟨eq ▸ reaches_guard start,lift p ran,final_pc.1,final_pc.2.2,bound,
    FFTError.polynomial _ returned bound⟩

end OriginalClosure.FFTNativeSuffix
