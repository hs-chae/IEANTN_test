import ISAIndependent.Application.Model
import ISAIndependent.Image

namespace FreshA64.Application

/-- The 164 file bytes are present at their ELF virtual addresses. -/
def BytesLoaded (m : ByteMem) : Prop :=
  ∀ k : Fin 164, m (base + k.val.toUInt64) = producerBytes[k.val]!

set_option maxRecDepth 65536 in
theorem image_bytes : BytesLoaded producerMem := by
  unfold BytesLoaded
  decide +kernel

set_option maxRecDepth 65536 in
theorem image_code : CodeLoaded producerMem := by
  unfold CodeLoaded
  decide +kernel

theorem codeLoaded_of_bytes {m : ByteMem} (b : BytesLoaded m) : CodeLoaded m := by
  intro j
  have h (k : Nat) (hk : k < 4) :
      m (base + (4*j.val).toUInt64 + k.toUInt64) =
        producerMem (base + (4*j.val).toUInt64 + k.toUInt64) := by
    have tj : 4*j.val+k < 164 := by omega
    have e (x y : Nat) : base+x.toUInt64+y.toUInt64 = base+(x+y).toUInt64 := by
      simp only [UInt64.add_assoc, Nat.toUInt64, UInt64.ofNat_add]
    rw [e]
    exact (b ⟨_, tj⟩).trans (image_bytes ⟨_, tj⟩).symm
  have h0 := h 0 (by decide)
  simp only [show (0 : Nat).toUInt64 = 0 by decide, UInt64.add_zero] at h0
  rw [← image_code j]
  unfold fetch
  erw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  rfl

/-- A concrete least-privilege mapping realizing the caller's executable and output regions. -/
def exampleMap : FlatMap :=
  let output := fun a : Word => decide (0x420008 ≤ a.toNat ∧ a.toNat < 0x421008)
  ⟨fun a => decide (0x400000 ≤ a.toNat ∧ a.toNat < 0x4000a4), output, output, true⟩

set_option maxRecDepth 65536 in
theorem exampleMap_ok : MappingOK exampleMap := by
  constructor
  · decide +kernel
  · have h : ∀ j : Fin 512, storePermitted exampleMap (some (slot j.val, 0)) = true := by decide +kernel
    intro j hj v
    exact h ⟨j,hj⟩
  · have h : ∀ j : Fin 512, permitted exampleMap.readable (slot j.val) 8 = true := by decide +kernel
    intro j hj
    exact h ⟨j,hj⟩

end FreshA64.Application
