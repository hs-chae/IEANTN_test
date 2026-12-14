import AslClosure.Machine
import ASL.PlatformMemory
import ASL.MemoryRelation

namespace AslClosure.Ports.Pages
open BinaryLCM BinaryLCM.Reference BinaryLCM.ASL.Platform

/-- Whole-page permissions sufficient for the routine's instruction and data
addresses. Arbitrary caller data bytes are preserved at every location. -/
def permissions (a : Address) : Option Protection :=
  let page := a.toNat / 4096
  if page == 0x400 then some ⟨true,false,true⟩ else
    if page == 0x420 || page == 0x421 then some ⟨true,true,false⟩ else none

def withPages (m : Memory) : Memory := {m with protection := permissions}

theorem byte_same (m : Memory) (a : Address) : (withPages m).byte a = m.byte a := rfl

private def canonical : Memory := ⟨fun _ => 0, permissions⟩

theorem access_pages (m : Memory) (mode : Memory.Access) (a : Address) (n : Nat) :
    (withPages m).accessible mode a n = canonical.accessible mode a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.accessible]
    rw [ih]
    rfl

private theorem fetched : ∀ i : Fin 41, canonical.accessible .fetch (site i) 4 = true := by decide +kernel
private theorem stored : ∀ i : Fin 512, canonical.accessible .write (slot i) 8 = true := by decide +kernel

theorem fetch_mapped (m : Memory) (i : Fin 41) : (withPages m).accessible .fetch (site i) 4 = true :=
  (access_pages m _ _ _).trans (fetched i)

theorem store_mapped (m : Memory) (i : Fin 512) : (withPages m).accessible .write (slot i) 8 = true :=
  (access_pages m _ _ _).trans (stored i)

theorem stage_fetch (m : Memory) (i : Fin 41) (h : m.accessible .fetch (site i) 4 = true) :
    stage1 (withPages m) (site i) 4 .fetch = stage1 m (site i) 4 .fetch := by
  simp only [stage1,fetch_mapped,h]

theorem stage_store (m : Memory) (i : Fin 512) (h : m.accessible .write (slot i) 8 = true) :
    stage1 (withPages m) (slot i) 8 .write = stage1 m (slot i) 8 .write := by
  simp only [stage1,store_mapped,h]

theorem read_same (m : Memory) (a : Address) (n : Nat) :
    (withPages m).loadLE a n = m.loadLE a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.loadLE,ih,byte_same]

theorem store_through (m : Memory) (a : Address) (v : BitVec 64) (n : Nat) :
    (withPages m).storeLE a v n = withPages (m.storeLE a v n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.storeLE,ih]
    rfl

theorem reached_fetch (s : State) (i : Fin 41) (pc : s.pc = site i)
    (hx : s.mem.accessible .fetch s.pc 4 = true) :
    memoryFetch {s with mem := withPages s.mem} = memoryFetch s := by
  have valid := sitePlatform i
  rw [memoryFetch_original,fetch_eq s (pc ▸ valid.1) (pc ▸ valid.2) hx]
  rw [fetch_eq _ (pc ▸ valid.1) (pc ▸ valid.2) (pc ▸ fetch_mapped s.mem i)]
  exact congrArg some (read_same s.mem s.pc 4)

theorem reached_store (m : Memory) (i : Fin 512) (v : BitVec 64)
    (hw : m.accessible .write (slot i) 8 = true) :
    memoryWrite (withPages m) (slot i) v = (memoryWrite m (slot i) v).map withPages := by
  have valid := slotPlatform i
  rw [store_aligned _ _ _ valid.1 valid.2 (store_mapped m i),store_aligned _ _ _ valid.1 valid.2 hw]
  exact congrArg some (store_through m (slot i) v 8)

theorem old_page_obstruction :
    ¬ ∃ outcome : Nat → Bool, ∀ a : Address,
      (stage1 (projectMemory initialMemory) a 8 .write).fault = outcome (a.toNat / 4096) := by
  rintro ⟨fn,h⟩
  have left : (stage1 (projectMemory initialMemory) 0x420000 8 .write).fault = true := by decide +kernel
  have right : (stage1 (projectMemory initialMemory) 0x420008 8 .write).fault = false := by decide +kernel
  have h₁ : true = fn 0x420 := left.symm.trans (h 0x420000)
  have h₂ : false = fn 0x420 := right.symm.trans (h 0x420008)
  exact Bool.noConfusion (h₁.trans h₂.symm)

end AslClosure.Ports.Pages
