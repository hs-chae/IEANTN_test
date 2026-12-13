import FreshFP.FftwImage

namespace FreshFP

def returnPC : UInt64 := 0x430018
def outBase : UInt64 := 0x440000

def initial (im : Image) := start im returnPC outBase

def finished (im : Image) (fuel : Nat) : Action Patch := runTo im returnPC fuel (initial im)

def fftwFinal : Patch := (finished fftw 26).closed.getD (initial fftw)

theorem run_of_closed {t : Action α} {v : α} (h : t.closed = some v) (caller : Caller) :
    t.run caller = some v := by
  cases t <;> simp_all [Action.closed, Action.run]

def outputReads (im : Image) (s : Patch) (n : Nat) : Action (List UInt64) :=
  (List.range n).mapM fun i => do
    return (← readLE im s (outBase+(8*i).toUInt64) 8).toUInt64

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem fftwReturned (caller : Caller) : (finished fftw 26).run caller = some fftwFinal :=
  run_of_closed (by decide +kernel) caller

theorem fftwCoefficients (caller : Caller) :
    (outputReads fftw fftwFinal 17).run caller = some fftwExpected.toList :=
  run_of_closed (by decide +kernel) caller

theorem fftwPC : fftwFinal.pc = returnPC := by decide +kernel

theorem fftwStoreSpan : ∀ p ∈ fftwFinal.bytes,
    outBase.toNat ≤ p.1.toNat ∧ p.1.toNat < outBase.toNat + 136 := by decide +kernel

theorem fftwRegSpan : ∀ p ∈ fftwFinal.regs, p.1 = 0 ∨ p.1 = 8 ∨ p.1 = 30 := by decide +kernel

theorem fftwVecSpan : ∀ p ∈ fftwFinal.vecs, p.1 ≤ 2 := by decide +kernel

theorem lookup_none {κ α : Type} [BEq κ] [LawfulBEq κ] {k : κ} (l : List (κ × α))
    (h : ∀ p ∈ l, p.1 ≠ k) : lookup k l = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    have hn := h p (by simp)
    have ht : ∀ q ∈ ps, q.1 ≠ k := fun q hq => h q (by simp [hq])
    cases p with
    | mk j v => simp [lookup, Ne.symm hn, ih ht]

theorem fftwOutside (c : Caller) (a : UInt64) (h : a.toNat < outBase.toNat ∨
    outBase.toNat+136 ≤ a.toNat) : postMem fftw fftwFinal c a = postMem fftw (initial fftw) c a := by
  have hz : lookup a fftwFinal.bytes = none := by
    apply lookup_none
    intro p hp he
    have hb := fftwStoreSpan p hp
    rw [he] at hb
    omega
  simp [postMem,hz,initial,start,lookup]

end FreshFP
