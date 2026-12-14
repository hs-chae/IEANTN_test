import AslClosure.LeafAttrs
import AslClosure.CacheRegisters

namespace AslClosure.Ports.Tables
open BinaryLCM.Reference

def pageAt (a : Address) : Option Page :=
  let p := a.toNat / 4096
  if p = Page.code.number then some .code
  else if p = Page.low.number then some .low
  else if p = Page.high.number then some .high
  else none

def Page.protection : Page → Protection
  | .code => ⟨true,false,true⟩
  | .low | .high => ⟨true,true,false⟩

def mapped (a : Address) : Option Protection := (pageAt a).map Page.protection

theorem pageAt_number {a : Address} {k : Page} (h : pageAt a = some k) : a.toNat / 4096 = k.number := by
  unfold pageAt at h
  dsimp only at h
  split at h
  · cases h; assumption
  · split at h
    · cases h; assumption
    · split at h
      · cases h; assumption
      · contradiction

/-- Every byte must lie on this leaf with its representable permission mapping.
This checks only input layout, before choosing the descriptor permission path. -/
def covers (m : Memory) (k : Page) (a : Address) : Nat → Bool
  | 0 => true
  | n+1 => (pageAt a == some k && m.protection a == some k.protection) && covers m k (a+1) n

private theorem uniform (m : Memory) (k : Page) (a : Address) (n : Nat) (mode : Memory.Access)
    (h : covers m k a n = true) :
    m.accessible mode a n = (n == 0 || Memory.permits mode (some k.protection)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [covers,Bool.and_eq_true,beq_iff_eq] at h
    rw [Memory.accessible,h.1.2,ih (a+1) h.2]
    cases n <;> simp

structure View where
  address : Address
  guarded : Bool
  cached : Option (Page × Stage.Permission.Bits)
  leafWord : BitVec 64 := 0
  source : Option (Cache.Attrs × Stage.WalkFlags.Fields) := none

noncomputable def View.attributes (v : View) (mode : Memory.Access) : Option Cache.Attrs :=
  match v.source with
  | some (attrs,_) => some attrs
  | none => do
    let (index,sh) ← attrFields v.leafWord
    Cache.decodeFor Cache.pe Cache.mairBanks mode index sh

def View.requests (v : View) : Stage.WalkFlags.Fields :=
  match v.source with
  | some (_,flags) => flags
  | none => corrected

def viewed (k : Page) (t : Translation) : View :=
  ⟨t.address,t.guardPage,some (k,t.rights),t.leafWord,some (t.attrs,t.requests)⟩

noncomputable def inspect (m : Memory) (a : Address) (lookup : Memory.Access := .read) : Option View :=
  match pageAt a with
  | some k =>
    if m.protection a == some k.protection then do
      let t ← walk m a lookup
      return viewed k t
    else some ⟨a,false,none,0,none⟩
  | none => some ⟨a,false,none,0,none⟩

noncomputable def check (v : View) (m : Memory) (a : Address) (n : Nat) (mode : Memory.Access) : Bool :=
  match v.cached with
  | none => Stage.Permission.region m mode a n
  | some (k,b) =>
    if n != 0 && covers m k a n then
      Stage.Permission.execute b Cache.wxn mode == some .clear
    else Stage.Permission.region m mode a n

structure Summary (m : Memory) (a : Address) (v : View) : Prop where
  address : v.address = a
  gp : v.guarded = false
  attrs : attrFields v.leafWord = some (0,0)
  decoded : ∀ mode, v.attributes mode = some (Cache.expected false)
  initialized : v.requests = corrected
  grants : ∀ n mode, check v m a n mode = m.accessible mode a n

private theorem fallback (m : Memory) (a : Address) : Summary m a ⟨a,false,none,0,none⟩ :=
  by
  refine ⟨rfl,rfl,word_zero,?_,rfl,fun n mode => Stage.Permission.region_eq m mode a n⟩
  intro mode
  simp only [View.attributes,word_zero,Option.bind_eq_bind,Option.bind_some]
  exact Cache.realized _ _

theorem selected (m : Memory) (a : Address) (lookup : Memory.Access := .read) : ∃ v, inspect m a lookup = some v ∧ Summary m a v := by
  cases hc : pageAt a with
  | none => exact ⟨_,by simp [inspect,hc],fallback m a⟩
  | some k =>
    by_cases hp : m.protection a = some k.protection
    · have pn := pageAt_number hc
      obtain ⟨t,ht⟩ : ∃ t, walk m a lookup = some t := ⟨_,reached m k a pn lookup⟩
      have id := identity m k a pn lookup
      have fl := leaf_flags m k a pn lookup
      simp only [ht,Option.map_some,Option.some.injEq,Prod.mk.injEq] at id fl
      have fields := page_attributes m k a pn lookup
      rw [ht,Option.bind_some] at fields
      have result := reached m k a pn lookup
      rw [ht,Option.some.injEq] at result
      have returnedAttrs : t.attrs = Cache.expected false := congrArg Translation.attrs result
      have initialized : t.requests = corrected := congrArg Translation.requests result
      refine ⟨viewed k t,by simp [inspect,hc,hp,ht],id,fl.2,fields,fun _ => congrArg some returnedAttrs,initialized,?_⟩
      intro n mode
      by_cases covered : n != 0 && covers m k a n
      · have pair : (n != 0) = true ∧ covers m k a n = true := by simpa only [Bool.and_eq_true] using covered
        have original := uniform m k a n mode pair.2
        have source := permissions m k a pn mode false lookup
        rw [ht] at source
        simp only [Option.bind_some] at source
        simp only [check,viewed,covered,ite_true,Cache.wxn_clear,source,original]
        have nz : n ≠ 0 := by simpa using pair.1
        cases k <;> cases mode <;> simp [Page.protection,Memory.permits,nz]
      · simp [check,viewed,covered,Stage.Permission.region_eq]
    · exact ⟨_,by simp [inspect,hc,hp],fallback m a⟩

end AslClosure.Ports.Tables
