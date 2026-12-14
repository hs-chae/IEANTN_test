import AslClosure.CacheAttribute
import AslClosure.PageView
import AslClosure.PageReturn

namespace AslClosure.Ports.Pages
open BinaryLCM BinaryLCM.Reference Tables

theorem permission_map (a : Address) : permissions a = Tables.mapped a := by
  by_cases hc : a.toNat / 4096 = 0x400
  · simp [permissions,Tables.mapped,pageAt,Page.number,Page.protection,hc]
  · by_cases hl : a.toNat / 4096 = 0x420
    · simp [permissions,Tables.mapped,pageAt,Page.number,Page.protection,hl]
    · by_cases hh : a.toNat / 4096 = 0x421 <;>
        simp [permissions,Tables.mapped,pageAt,Page.number,Page.protection,hc,hl,hh]

private theorem cover_range (m : Memory) (k : Page) (a : Address) (n : Nat)
    (h : ∀ i, i < n → pageAt (a+BitVec.ofNat 64 i) = some k) :
    covers (withPages m) k a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have now : pageAt a = some k := by simpa using h 0 (by omega)
    have cell : (withPages m).protection a = some k.protection := by
      change permissions a = _
      rw [permission_map,Tables.mapped,now]; rfl
    have rest : ∀ i, i < n → pageAt ((a+1)+BitVec.ofNat 64 i) = some k := by
      intro i hi
      convert h (i+1) (by omega) using 2
      simp only [BitVec.ofNat_add,BitVec.add_assoc]
      rw [BitVec.add_comm (1 : BitVec 64)]
      rfl
    simp only [covers,now,cell,beq_self_eq_true,Bool.true_and]
    exact ih (a+1) rest

def outputPage (i : Fin 512) : Page := if (slot i).toNat / 4096 = Page.low.number then .low else .high

private theorem code_cells : ∀ i : Fin 41, ∀ j : Fin 4, pageAt (site i + BitVec.ofNat 64 j) = some .code := by decide +kernel
private theorem buffer_cells : ∀ i : Fin 512, ∀ j : Fin 8, pageAt (slot i + BitVec.ofNat 64 j) = some (outputPage i) := by decide +kernel

/-- The mapped live consumer uses the two physical table descriptors and the
leaf's AP/XN and memory-attribute fields for the whole interval. -/
structure Routed (m : Memory) (k : Page) (a : Address) (n : Nat) (mode : Memory.Access) : Prop where
  observed : ∃ t v, walk m a mode = some t ∧ inspect m a mode = some v ∧
    v.cached = some (k,t.rights) ∧ v.address = a ∧ covers m k a n = true ∧
    v.leafWord = t.leafWord ∧ v.source = some (t.attrs,t.requests) ∧
    v.attributes mode = some (Cache.expected false) ∧ v.requests = corrected ∧
    ((attrFields v.leafWord).bind fun f => Cache.decodeFor Cache.pe Cache.mairBanks mode f.1 f.2) =
      some (Cache.expected false) ∧
    check v m a n mode = (Stage.Permission.execute t.rights false mode == some .clear)

private theorem routed (m : Memory) (k : Page) (a : Address) (n : Nat) (hn : 0<n) (mode : Memory.Access)
    (cells : ∀ i, i<n → pageAt (a+BitVec.ofNat 64 i) = some k) :
    Routed (withPages m) k a n mode := by
  have hc : pageAt a = some k := by simpa using cells 0 hn
  have same : (withPages m).protection a = some k.protection := by
    change permissions a = _
    rw [permission_map,Tables.mapped,hc]; rfl
  have cov := cover_range m k a n cells
  have pn := pageAt_number hc
  obtain ⟨t,ht⟩ : ∃ t, walk (withPages m) a mode = some t := ⟨_,reached _ _ _ pn mode⟩
  have id := identity (withPages m) k a pn mode
  simp only [ht,Option.map_some,Option.some.injEq] at id
  have attrs := page_attributes (withPages m) k a pn mode
  rw [ht,Option.bind_some] at attrs
  have result := reached (withPages m) k a pn mode
  rw [ht,Option.some.injEq] at result
  refine ⟨t,viewed k t,ht,?_,rfl,id,cov,rfl,rfl,congrArg some (congrArg Translation.attrs result),
    congrArg Translation.requests result,?_,?_⟩
  · simp [inspect,hc,same,ht]
  · change ((attrFields t.leafWord).bind _) = _
    rw [attrs,Option.bind_some]
    exact Cache.realized _ _
  · simp [check,viewed,cov,Nat.ne_of_gt hn,Cache.wxn_clear]

/-- The routing property holds after every finite sequence of earlier stores.
It covers all 41 aligned instruction sites and all 512 possible output slots. -/
theorem all_accesses (m : Memory) (stores : List Store) :
    (∀ i : Fin 41, Routed (Reference.storeResult (withPages m) stores) .code (site i) 4 .fetch) ∧
    (∀ i : Fin 512, Routed (Reference.storeResult (withPages m) stores) (outputPage i) (slot i) 8 .write) := by
  rw [stores_through]
  exact ⟨fun i => routed _ _ _ _ (by decide) _ (fun j h => code_cells i ⟨j,h⟩),
    fun i => routed _ _ _ _ (by decide) _ (fun j h => buffer_cells i ⟨j,h⟩)⟩

end AslClosure.Ports.Pages
