import OriginalClosure.RawAddWorkloads

namespace OriginalClosure.RawAddFFT
open FreshFP SemanticFP FFTCore FFTWPoly ZeroFreeFFT
set_option maxRecDepth 131072
set_option maxHeartbeats 6000000

def fields (l : Layout) (s : S) :=
  Scalar.Raw.decode (Scalar.wordAt l.im ((s.pc-l.im.textBase).toNat/4))

def replaceAdd (l : Layout) (fallback : S → Option S) (s : S) : Option S :=
  match fields l s with
  | some (.add,d,n,m) => ExactTiny.fftWith RawAdd.lane false d n m s
  | _ => fallback s

private theorem decoded {l : Layout} {code : Array (Option Instr)}
    (table : Scalar.Raw.audited Scalar.Raw.fftTag l.im code=true) (size : l.im.text.size≤4*code.size)
    {s : S} {d n m} (op : fields l s=some (.add,d,n,m)) :
    FFT.current l code s=some (.bin .add d n m false) := by
  have eq := Scalar.Raw.at_pc table size rfl ((s.pc-l.im.textBase).toNat/4)
  change fields l s=Scalar.Raw.fftTag (FFT.current l code s) at eq
  rw [op] at eq
  cases q : FFT.current l code s with
  | none => simp [q,Scalar.Raw.fftTag] at eq
  | some ins =>
    cases ins <;> simp [q,Scalar.Raw.fftTag] at eq
    case bin f rd rn rm both =>
      cases both <;> simp at eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      rfl

private theorem old_step {l code} (s : S) {d n m}
    (op : FFT.current l code s=some (.bin .add d n m false)) :
    FFT.step l code s=ExactTiny.fftWith ExactTiny.oldLane false d n m s := by
  by_cases al : s.pc.toNat%4=0
  · cases h : Arm.sourceBinary .add s.lo[n]! s.lo[m]! with
    | none => simp [FFT.step,op,ExactTiny.fftWith,ExactTiny.oldLane,al,h,SemanticFP.translate]
    | some pair =>
      obtain ⟨w,ix⟩ := pair
      cases ix <;> simp [FFT.step,op,ExactTiny.fftWith,ExactTiny.oldLane,al,h,SemanticFP.translate,
                         RegisterSource.inexact_eq,Arm.updateFPSR]
  · simp [FFT.step,ExactTiny.fftWith,al]

/-- A source-bound scalar FADD in either FFT ELF now uses full raw FADD.
    Every previously accepted step of the normative finite workload lifts. -/
theorem preserves {l : Layout} {code : Array (Option Instr)}
    (table : Scalar.Raw.audited Scalar.Raw.fftTag l.im code=true) (size : l.im.text.size≤4*code.size)
    (fallback : S → Option S) (keep : ∀ {s t}, FFT.step l code s=some t → fallback s=some t)
    {s t} (old : FFT.step l code s=some t) : replaceAdd l fallback s=some t := by
  unfold replaceAdd
  split
  next d n m e =>
    rw [old_step s (decoded table size e)] at old
    exact RawAdd.fft_preserve (AddOverflow.fft_preserve (ExactTiny.fft_preserves old))
  next => exact keep old

theorem raw_result {l fallback} (s : S) {d n m} (fetched : fields l s=some (.add,d,n,m)) (al : s.pc.toNat%4=0) :
    ∃ w mask, RawAdd.Allowed mask ∧ replaceAdd l fallback s=some
      {vw {s with pc:=s.pc+4} d w 0 with fpsr:=s.fpsr ||| mask} := by
  obtain ⟨w,mask,legal,done⟩ := RawAdd.raw_total s.lo[n]! s.lo[m]! s.fpsr
  exact ⟨w,mask,legal,by simp [replaceAdd,fetched,ExactTiny.fftWith,al,done]⟩

private theorem sizes : vectorLayout.im.text.size≤4*sourceTable.size ∧
    FreshFP.Scalar.layout.im.text.size≤4*FreshFP.Scalar.ops.size ∧
    ScalarProcess.harnessLayout.im.text.size≤4*ScalarProcess.executableHarness.val.size := by
  rw [checkedTable,FreshFP.Scalar.checkedTable]
  decide +kernel

def vector (b : Bool) (seed : BitVec 128) := replaceAdd vectorLayout (RawAddWorkloads.vector b seed)

theorem two_lane {s : S} (b : Bool) (seed : BitVec 128)
    (image : NormalVectorMachine.fetch s=some NormalVectorMachine.raw) :
    vector b seed s=RawAdd.vectorStep NormalVectorMachine.raw s := by
  have data : fields vectorLayout s=none := by
    change Scalar.Raw.decode (NormalVectorMachine.fetch s)=none
    rw [image]; decide +kernel
  simp [vector,replaceAdd,data,RawAddWorkloads.vector,image]

theorem vector_preserves {s t} (b : Bool) (seed : BitVec 128) (old : FFT.step vectorLayout sourceTable s=some t) :
    vector b seed s=some t := by
  apply preserves Scalar.Raw.fft_table sizes.1 _ _ old
  intro u v eq
  apply RawAddWorkloads.vector_keep
  apply NormalVectorMachine.keep
  apply TinyWorkload.keep_vector
  rwa [Dup.step_eq]

def process (b : Bool) (seed : BitVec 128) (s : S) : Option S :=
  if s.pc≥ScalarProcess.startPC then
    replaceAdd ScalarProcess.harnessLayout (Scalar.Raw.fft ScalarProcess.harnessLayout ScalarProcess.executableHarness.val b seed) s
  else if s.pc≥ScalarProcess.base+0x44 then
    replaceAdd FreshFP.Scalar.layout (Scalar.Raw.fft FreshFP.Scalar.layout FreshFP.Scalar.ops b seed) s
  else ScalarProcess.step FreshFP.Scalar.ops s

theorem scalar_body_result {s : S} {d n m} (b : Bool) (seed : BitVec 128)
    (body : s.pc<ScalarProcess.startPC) (entry : s.pc≥ScalarProcess.base+0x44)
    (hit : fields FreshFP.Scalar.layout s=some (.add,d,n,m)) (aligned : s.pc.toNat%4=0) :
    ∃ w mask, RawAdd.Allowed mask ∧ process b seed s=some
      {vw {s with pc:=s.pc+4} d w 0 with fpsr:=s.fpsr ||| mask} := by
  simp only [process,show ¬s.pc≥ScalarProcess.startPC from UInt64.not_le.mpr body,ite_false,entry,ite_true]
  exact raw_result s hit aligned

theorem process_preserves {s t} (b : Bool) (seed : BitVec 128) (ok : Process.step FreshFP.Scalar.ops s=some t) :
    process b seed s=some t := by
  unfold process
  split
  next h =>
    apply preserves Scalar.Raw.harness_table sizes.2.2 _ _ (by simpa [Process.step,h] using ok)
    intro u v e; rwa [Scalar.Raw.harness]
  next h =>
    split
    next k =>
      apply preserves Scalar.Raw.scalar_table sizes.2.1 _ _ (by simpa [Process.step,h,k] using ok)
      intro u v e; rwa [Scalar.Raw.scalar]
    next k => simpa [Process.step,h,k] using ok

private theorem transport {g : S → Option S} {f : Bool → BitVec 128 → S → Option S} {valid : S → Prop}
    (keep : ∀ {s t} b v, g s=some t → f b v s=some t) (inputs : Nat → S → Bool × BitVec 128)
    {k s t} (run : Path g valid k s t) (i : Nat) : Vector.schedule f inputs i k s=some t := by
  induction run generalizing i with
  | stop => rfl
  | next _ eq _ ih => simpa [Vector.schedule,keep _ _ eq] using (ih (i+1))

theorem scalar_polynomial (inputs : Nat → S → Bool × BitVec 128) (i : Nat) :
    ∃ t, Vector.schedule process inputs i 10814 ScalarProcess.initial=some t ∧
      FFTError.Enclosed (ScalarProcess.coeffAt t t.x[1]!) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨t,run⟩ := Process.firstWrite
  exact ⟨t,transport process_preserves inputs run.path i,FFTError.processResult run⟩

theorem vector_polynomial (inputs : Nat → S → Bool × BitVec 128) (i : Nat) :
    ∃ t, Vector.schedule vector inputs i 4959 concreteEntry=some t ∧
      t.pc=0x210c1c ∧ t.fpsr=16 ∧ FFTError.Enclosed (coeff t) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨t,path,pc,flags,_⟩ := FFT.vectorBody
  exact ⟨t,transport vector_preserves inputs path i,pc,flags,FFTError.vectorResult path⟩

end OriginalClosure.RawAddFFT
