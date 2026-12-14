import OriginalClosure.DupMachine

namespace OriginalClosure.Dup
open FreshFP FFTCore SemanticFP FFTWPoly ZeroFreeFFT

private def tag : Option Instr → Bool | some (.dup ..) => true | _ => false

private def row (raw : Option (BitVec 32)) (op : Option Instr) : Bool :=
  (raw.any accepts == tag op) && match op with
  | some (.dup d n) => d<32 && n<32 &&
    (raw==some (pack true 8 (BitVec.ofNat 5 d) (BitVec.ofNat 5 n)) ||
     raw==some (pack true 24 (BitVec.ofNat 5 d) (BitVec.ofNat 5 n)))
  | _ => true

set_option maxRecDepth 131072
set_option maxHeartbeats 10000000

theorem image : Scalar.bound (fun i => row (Scalar.wordAt vectorLayout.im i)) sourceTable=true := by
  apply WordTable.bound row
  rw [checkedTable]
  decide +kernel

private theorem size : vectorLayout.im.text.size≤4*sourceTable.size := by rw [checkedTable]; decide +kernel

private theorem identified (i : Nat) : (Scalar.wordAt vectorLayout.im i).any accepts=tag sourceTable[i]?.join := by
  cases entry : sourceTable[i]? with
  | some v =>
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Scalar.bound_at image entry)).1
  | none =>
    have outer := Array.getElem?_eq_none_iff.mp entry
    cases raw : Scalar.wordAt vectorLayout.im i with
    | none => rfl
    | some w => have small := WordTable.fetched_inside raw; have := size; omega

private theorem entry {α} {xs : Array (Option α)} {i : Nat} {x} (h : xs[i]?.join=some x) : xs[i]?=some (some x) := by
  cases found : xs[i]? with
  | none => simp [found] at h
  | some val => simpa [found] using h

def step (choice : Bool) (seed : BitVec 128) (s : S) : Option S :=
  let raw := Scalar.wordAt vectorLayout.im ((s.pc-vectorLayout.im.textBase).toNat/4)
  if raw.any accepts then physical_step raw choice seed s
  else Scalar.Raw.fft vectorLayout sourceTable choice seed s

theorem step_eq (choice : Bool) (seed : BitVec 128) : step choice seed=FFT.step vectorLayout sourceTable := by
  funext s
  let i := (s.pc-vectorLayout.im.textBase).toNat/4
  have word := identified i
  change _=tag (FFT.current vectorLayout sourceTable s) at word
  cases pc : FFT.current vectorLayout sourceTable s with
  | none => simp [step,word,pc,i,tag,Scalar.Raw.vector] at *
  | some ins =>
    cases ins <;> try (solve | simp [step,word,pc,i,tag,Scalar.Raw.vector] at *)
    case dup d n =>
      have checked := Scalar.bound_at image (entry pc)
      change row (Scalar.wordAt vectorLayout.im i) (some (.dup d n))=true at checked
      simp only [row,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at checked
      obtain ⟨_,⟨hd,hn⟩,forms⟩ := checked
      have dsmall : (BitVec.ofNat 5 d).toNat=d := Nat.mod_eq_of_lt hd
      have nsmall : (BitVec.ofNat 5 n).toNat=n := Nat.mod_eq_of_lt hn
      have outer := pc
      unfold FFT.current at outer
      have yes : (Scalar.wordAt vectorLayout.im i).any accepts=true := word.trans (by simp [pc,tag])
      change (if (Scalar.wordAt vectorLayout.im i).any accepts then physical_step (Scalar.wordAt vectorLayout.im i) choice seed s
              else Scalar.Raw.fft vectorLayout sourceTable choice seed s)=_
      simp only [yes,ite_true]
      rcases forms with fr|fr
      · rw [fr,same_action choice seed s 8 _ _ (Or.inl rfl)]
        by_cases al : s.pc.toNat%4=0 <;> simp [FFT.step,tickIn,pc,outer,al,dsmall,nsmall]
      · rw [fr,same_action choice seed s 24 _ _ (Or.inr rfl)]
        by_cases al : s.pc.toNat%4=0 <;> simp [FFT.step,tickIn,pc,outer,al,dsmall,nsmall]

theorem raw_site : Scalar.wordAt vectorLayout.im 163=some (pack true 8 1 8) ∧
    pack true 8 1 8=0x4e080d01#32 ∧ pack true 24 1 8=0x4e180d01#32 := by decide +kernel

/-- The scoped fetch amendment changes exactly bit 20 at the reached DUP site. -/
def fetch (alternative : Bool) (i : Nat) :=
  if alternative && i==163 then some (pack true 24 1 8) else Scalar.wordAt vectorLayout.im i

def amended (alternative : Bool) (choice : Bool) (seed : BitVec 128) (s : S) : Option S :=
  let raw := fetch alternative ((s.pc-vectorLayout.im.textBase).toNat/4)
  if raw.any accepts then physical_step raw choice seed s else Scalar.Raw.fft vectorLayout sourceTable choice seed s

theorem amendment (alt choice : Bool) (seed : BitVec 128) : amended alt choice seed=step choice seed := by
  funext s
  by_cases atSite : (s.pc-vectorLayout.im.textBase).toNat/4=163
  · cases alt
    · simp [amended,step,fetch]
    · simp [amended,step,fetch,atSite,raw_site.1]
      exact (old_alias_failure 1 8).2 choice seed s
  · simp [amended,step,fetch,atSite]

theorem polynomial (alt : Bool) (inputs : Nat → S → Bool × BitVec 128) (i : Nat) :
    ∃ t, Vector.schedule (amended alt) inputs i 4959 concreteEntry=some t ∧
      t.pc=0x210c1c ∧ t.fpsr=16 ∧ FFTError.Enclosed (coeff t) ∧ PolynomialCertificate 16 canonicalReal := by
  have eq : amended alt=Scalar.Raw.fft vectorLayout sourceTable :=
    funext fun b => funext fun v => (amendment alt b v).trans ((step_eq b v).trans (Scalar.Raw.vector b v).symm)
  rw [eq]
  exact Scalar.Raw.vector_polynomial inputs i

end OriginalClosure.Dup
