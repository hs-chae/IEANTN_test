import OriginalClosure.NormalAddMachine
import OverflowObserve

namespace OriginalClosure.NormalVectorMachine
open FreshFP FFTCore SemanticFP FFTWPoly ZeroFreeFFT
set_option maxRecDepth 131072
set_option maxHeartbeats 6500000

def raw := 0x4e62d480#32
def fetch (s : S) := Scalar.wordAt vectorLayout.im ((s.pc-vectorLayout.im.textBase).toNat/4)

private def row (w : Option (BitVec 32)) (action : Option Instr) : Bool :=
  w != some raw || action==some (.bin .add 0 4 2 true)

theorem table : Scalar.bound (fun i => row (Scalar.wordAt vectorLayout.im i)) sourceTable=true := by
  apply WordTable.bound row
  rw [checkedTable]
  decide +kernel

theorem instruction {s : S} (h : fetch s=some raw) :
    FFT.current vectorLayout sourceTable s=some (.bin .add 0 4 2 true) := by
  let i := (s.pc-vectorLayout.im.textBase).toNat/4
  change Scalar.wordAt vectorLayout.im i=some raw at h
  have size : vectorLayout.im.text.size≤4*sourceTable.size := by rw [checkedTable]; decide +kernel
  have read := WordTable.fetched_inside h
  have bounded : i<sourceTable.size := by omega
  have e := Array.getElem?_eq_some_iff.mpr ⟨bounded,rfl⟩
  have record := Scalar.bound_at table e
  change sourceTable[i]?.join=_
  simpa [row,h,e] using record

private theorem old_source {s : S} (h : fetch s=some raw) (b : Bool) (seed : BitVec 128) :
    Dup.step b seed s=ExactTiny.fftWith ExactTiny.oldLane true 0 4 2 s := by
  have pc := instruction h
  have index := pc
  unfold FFT.current at index
  rw [Dup.step_eq,←Vector.vector_step b seed,Vector.two_lane_states b seed s _ _ _ _ pc]
  have scalar (x y : UInt64) : Float64.operate .add x y=Arm.sourceBinary .add x y :=
    (operate_eq_reference _ _ _).trans (Arm.binary_source_agrees _ _ _)
  by_cases aligned : s.pc.toNat%4=0
  · cases l : Arm.sourceBinary .add s.lo[4]! s.lo[2]! with
    | none => simp [tickIn,ExactTiny.fftWith,ExactTiny.oldLane,aligned,index,scalar,l]
    | some pair =>
      obtain ⟨low,ix⟩ := pair
      cases hi : Arm.sourceBinary .add s.hi[4]! s.hi[2]! with
      | none => simp [tickIn,ExactTiny.fftWith,ExactTiny.oldLane,aligned,index,scalar,l,hi]
      | some pair =>
        obtain ⟨high,hx⟩ := pair
        cases ix <;> cases hx <;>
          simp [tickIn,ExactTiny.fftWith,ExactTiny.oldLane,aligned,index,scalar,l,hi,
            RegisterSource.inexact_eq,Arm.updateFPSR]
  · simp [tickIn,ExactTiny.fftWith,aligned]

theorem tiny_source {s : S} (h : fetch s=some raw) (b : Bool) (seed : BitVec 128) :
    TinyWorkload.vector b seed s=ExactTiny.fftWith ExactTiny.lane true 0 4 2 s := by
  unfold TinyWorkload.vector
  rw [old_source h]
  cases old : ExactTiny.fftWith ExactTiny.oldLane true 0 4 2 s with
  | some t => exact (ExactTiny.fft_preserves old).symm
  | none =>
    have bits : OriginalClosure.Scalar.Raw.decode (some raw)=none := by decide +kernel
    have fields : Vector.resolve .add raw=some (0,4,2,2) := Vector.resolves .add 0 4 2
    change TinyWorkload.fftAdd vectorLayout s=_
    unfold TinyWorkload.fftAdd
    change (fetch s).bind _=_
    rw [h]
    change (match Scalar.Raw.decode (some raw) with
      | some (.add,d,n,m) => ExactTiny.fftWith ExactTiny.lane false d n m s
      | _ => ExactTiny.vectorStep raw s)=_
    simp [bits,ExactTiny.vectorStep,fields]

def step (b : Bool) (seed : BitVec 128) (s : S) : Option S :=
  if fetch s=some raw then AddOverflow.vectorStep raw s else TinyWorkload.vector b seed s

theorem keep {s t : S} (b : Bool) (seed : BitVec 128) (ok : TinyWorkload.vector b seed s=some t) :
    step b seed s=some t := by
  by_cases h : fetch s=some raw
  · rw [tiny_source h] at ok
    have fields : Vector.resolve .add raw=some (0,4,2,2) := Vector.resolves .add 0 4 2
    simpa [step,h,AddOverflow.vectorStep,fields] using AddOverflow.fft_preserve ok
  · simpa [step,h] using ok

theorem total {s : S} (b : Bool) (seed : BitVec 128) (h : fetch s=some raw) (aligned : s.pc.toNat%4=0)
    (a : ExactTiny.Normal s.lo[4]!) (c : ExactTiny.Normal s.lo[2]!)
    (d : ExactTiny.Normal s.hi[4]!) (e : ExactTiny.Normal s.hi[2]!) :
    ∃ lo hi status, step b seed s=some {vw {s with pc:=s.pc+4} 0 lo hi with fpsr:=status} := by
  simp only [step,h,ite_true]
  exact AddOverflow.vector_normal s (Vector.resolves .add 0 4 2) aligned a c d e

theorem status {s t : S} (b : Bool) (seed : BitVec 128) (h : fetch s=some raw) (aligned : s.pc.toNat%4=0)
    (a : ExactTiny.Normal s.lo[4]!) (c : ExactTiny.Normal s.lo[2]!)
    (d : ExactTiny.Normal s.hi[4]!) (e : ExactTiny.Normal s.hi[2]!) (returned : step b seed s=some t) :
    t.fpsr.testBit 2=(s.fpsr.testBit 2 || decide (ExactTiny.overflowMidpoint≤|ExactTiny.sum s.lo[4]! s.lo[2]!|) ||
      decide (ExactTiny.overflowMidpoint≤|ExactTiny.sum s.hi[4]! s.hi[2]!|)) := by
  simp [step,h] at returned
  exact AddOverflow.vector_status (Vector.resolves .add 0 4 2) aligned a c d e returned

private theorem follows {i k s t} (inputs : Nat → S → Bool × BitVec 128)
    (run : Vector.schedule TinyWorkload.vector inputs i k s=some t) : Vector.schedule step inputs i k s=some t := by
  induction k generalizing i s with
  | zero => exact run
  | succ k ih =>
    cases old : TinyWorkload.vector (inputs i s).1 (inputs i s).2 s with
    | none => simp [Vector.schedule,old] at run
    | some u => simpa [Vector.schedule,keep _ _ old] using (ih (by simpa [Vector.schedule,old] using run))

theorem polynomial (inputs : Nat → S → Bool × BitVec 128) (i : Nat) :
    ∃ t, Vector.schedule step inputs i 4959 concreteEntry=some t ∧
      t.pc=0x210c1c ∧ t.fpsr=16 ∧ FFTError.Enclosed (coeff t) ∧
      PolynomialCertificate 16 canonicalReal := by
  obtain ⟨t,run,rest⟩ := TinyWorkload.vector_result inputs i
  exact ⟨t,follows inputs run,rest⟩

end OriginalClosure.NormalVectorMachine
