import SemanticFP.WordRounding
import SemanticFP.OperatorSource

namespace SemanticFP
open Arm UnpackSource

def exactBinary (op : Operator) (a b : Value) : ℚ :=
  match op with
  | .add => a.real+b.real | .sub => a.real-b.real
  | .mul => a.real*b.real | .div => a.real/b.real

private def arguments (op : Operator) (a b : Value) : Option (Bool × ℚ) :=
  match op with
  | .mul => some (xor a.sign b.sign,a.magnitude*b.magnitude)
  | .div => if b.magnitude=0 then none else some (xor a.sign b.sign,a.magnitude/b.magnitude)
  | .add | .sub =>
    let second := xor b.sign (decide (op=.sub))
    let v := a.real+signed second b.magnitude
    some (if v=0 then a.sign && second else decide (v<0), |v|)

private theorem argument_round (op : Operator) (a b : Value) : calculate op a b =
    (arguments op a b).bind fun (s,v) => round64 s v := by
  cases op <;> simp only [calculate,arguments,Option.bind_some,Option.bind_none] <;> split <;> rfl

private theorem sign_of_abs (v : ℚ) (z : Bool) : signed (if v=0 then z else decide (v<0)) |v| = v := by
  by_cases a : v=0
  · subst v; simp [signed]
  by_cases b : v<0
  · simp [a,b,signed,abs_of_neg b]
  · simp [a,b,signed,abs_of_nonneg (le_of_not_gt b)]

private theorem argument_exact (op : Operator) (a b : Value) (s : Bool) (v : ℚ)
    (ha : 0≤a.magnitude) (hb : 0≤b.magnitude) (arg : arguments op a b=some (s,v)) :
    0≤v ∧ signed s v=exactBinary op a b := by
  cases op with
  | add =>
    simp [arguments] at arg
    obtain ⟨rfl,rfl⟩ := arg
    exact ⟨abs_nonneg _,sign_of_abs _ _⟩
  | sub =>
    simp [arguments] at arg
    obtain ⟨rfl,rfl⟩ := arg
    have sign : signed (!b.sign) b.magnitude = -b.real := by cases h : b.sign <;> simp [Value.real,signed,h]
    exact ⟨abs_nonneg _,(sign_of_abs _ _).trans (by simp [exactBinary,sign,sub_eq_add_neg])⟩
  | mul =>
    simp [arguments] at arg
    obtain ⟨rfl,rfl⟩ := arg
    refine ⟨mul_nonneg ha hb,?_⟩
    cases x : a.sign <;> cases y : b.sign <;> simp [exactBinary,Value.real,signed,x,y]
  | div =>
    by_cases bz : b.magnitude=0
    · simp [arguments,bz] at arg
    simp [arguments,bz] at arg
    obtain ⟨rfl,rfl⟩ := arg
    refine ⟨div_nonneg ha hb,?_⟩
    cases x : a.sign <;> cases y : b.sign <;> simp [exactBinary,Value.real,signed,x,y,neg_div,div_neg]

/-- Every admitted machine result is compared against *all* finite binary64 words.
The specification decodes the actual returned word with the parsed Arm procedure. -/
def WordAccurate (op : Operator) (x y : UInt64) : Prop :=
  ∀ a b w ix, unpack64 x=some a → unpack64 y=some b → sourceBinary op x y=some (w,ix) →
    ∀ other : UInt64, ((unpack other false).cls=.zero ∨ (unpack other false).cls=.nonzero) →
      |exactBinary op a b-(unpack w false).value| ≤ |exactBinary op a b-(unpack other false).value|

private theorem successful {op : Operator} {x y w : UInt64} {ix : Bool} {a b : Value}
    (hx : unpack64 x=some a) (hy : unpack64 y=some b) (h : sourceBinary op x y=some (w,ix)) :
    ∃ s m, 0≤m ∧ signed s m=exactBinary op a b ∧ RoundSource.fromDefault s m=some (w,ix) := by
  rw [←binary_source_agrees,binary64,hx,hy] at h
  change calculate op a b = some (w,ix) at h
  rw [argument_round] at h
  cases he : arguments op a b with
  | none => simp [he] at h
  | some pair =>
    obtain ⟨s,m⟩ := pair
    simp only [he,Option.bind_some] at h
    obtain ⟨nonneg,exactness⟩ := argument_exact op a b s m (unpack_magnitude_nonneg hx) (unpack_magnitude_nonneg hy) he
    exact ⟨s,m,nonneg,exactness,(RoundSource.round_agrees _ _ nonneg).trans h⟩

theorem word_accurate (op : Operator) (x y : UInt64) : WordAccurate op x y := by
  intro a b w ix hx hy result other finiteOther
  obtain ⟨s,m,nonneg,exactness,rounded⟩ := successful hx hy result
  rw [←exactness]
  by_cases z : m=0
  · subst m
    rw [RoundSource.round_agrees _ _ nonneg] at rounded
    simp [round64] at rounded
    obtain ⟨rfl,rfl⟩ := rounded
    have zero : (unpack (zeroBits s) false).value=0 := by rw [cases64]; cases s <;> rfl
    simp [signed,zero]
  · exact returned_word_is_nearest s m (lt_of_le_of_ne nonneg (Ne.symm z)) w ix rounded other finiteOther

def TieEvenWord (op : Operator) (x y : UInt64) : Prop :=
  ∀ a b w ix, unpack64 x=some a → unpack64 y=some b → sourceBinary op x y=some (w,ix) →
    let m := |exactBinary op a b|
    let u : ℚ := (m/pow2 (exponent m))*2^52
    0<m → u-(⌊u⌋₊:ℕ)=1/2 → w.toNat%2=0

theorem tie_even_word (op : Operator) (x y : UInt64) : TieEvenWord op x y := by
  intro a b w ix hx hy result m u pos half
  obtain ⟨s,v,nonneg,exactness,rounded⟩ := successful hx hy result
  have actual : m=v := by
    dsimp [m]
    rw [←exactness]
    cases s <;> simp [signed,abs_of_nonneg nonneg]
  dsimp [u] at half
  rw [actual] at pos half
  exact returned_word_tie_even s v pos w ix rounded half

/-- Reached arithmetical instructions carry both parts of IEEE nearest-even. -/
def CorrectWord (op : Operator) (x y : UInt64) := WordAccurate op x y ∧ TieEvenWord op x y

theorem correct_word (op : Operator) (x y : UInt64) : CorrectWord op x y :=
  ⟨word_accurate op x y,tie_even_word op x y⟩

/-- A nonvacuous operation witness: the same four values appearing in both
unpacks and the actual source return must satisfy nearest and ties-to-even. -/
def ProducedWord (op : Operator) (x y : UInt64) : Prop :=
  ∃ a b w ix, unpack64 x=some a ∧ unpack64 y=some b ∧ sourceBinary op x y=some (w,ix) ∧
    (∀ other : UInt64, ((unpack other false).cls=.zero ∨ (unpack other false).cls=.nonzero) →
      |exactBinary op a b-(unpack w false).value| ≤ |exactBinary op a b-(unpack other false).value|) ∧
    (let m := |exactBinary op a b|
     let u : ℚ := (m/pow2 (exponent m))*2^52
     0<m → u-(⌊u⌋₊:ℕ)=1/2 → w.toNat%2=0)

theorem produced_word (op : Operator) (x y : UInt64) (h : admissible op x y) : ProducedWord op x y := by
  obtain ⟨⟨w,ix⟩,hw⟩ := (admitted_iff_return op x y).1 h
  rw [binary_source_agrees] at hw
  obtain ⟨a,b,hx,hy,_⟩ := h
  obtain ⟨near,even⟩ := correct_word op x y
  exact ⟨a,b,w,ix,hx,hy,hw,near a b w ix hx hy hw,even a b w ix hx hy hw⟩

end SemanticFP
