import AslClosure.WalkRepeat
import AslClosure.TableImage
import AslClosure.TableSource

namespace AslClosure.Ports.Tables
open BinaryLCM.Reference
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000

inductive Page | code | low | high deriving DecidableEq
def Page.number : Page → Nat | .code => 0x400 | .low => 0x420 | .high => 0x421
def Page.entry : Page → BitVec 64 | .code => codeLeaf | .low => lowLeaf | .high => highLeaf
def Page.location : Page → Address | .code => last | .low => last+256 | .high => last+264

def slotAddress (p : Layout) (base va : Address) (top bottom : Nat) : Address :=
  base ||| BitVec.ofNat 64 ((va.toNat / 2^bottom % 2^(top+1-bottom)) * 2^p.indexShift)

def frameNumber (p : Layout) (word : BitVec 64) : Nat :=
  word.toNat / 2^p.grain % 2^(p.addressTop+1-p.grain)

structure Translation where
  address : Address
  rights : Stage.Permission.Bits
  guardPage : Bool
  accessFlag : Bool
  tableAddress : Address
  leafAddress : Address
  tableWord : BitVec 64
  leafWord : BitVec 64

private def leafResult (p : Layout) (va t1 t2 : Address) (d1 d2 : BitVec 64) : Translation :=
  ⟨BitVec.ofNat 64 ((frameNumber p d2)*2^p.grain + va.toNat % 2^p.grain),
    ⟨BitVec.ofNat 3 (((d2.toNat / 2^p.apLow % 2^(p.apHigh+1-p.apLow))*2)+1),
     d2.getLsbD p.xn,d2.getLsbD p.pxn⟩,d2.getLsbD p.guarded,d2.getLsbD 10,t1,t2,d1,d2⟩

/-- The two-level normal leaf path with zero inherited table restrictions. The
physical fetches use the original physical-byte port. Block descriptors, misses
and unmodeled regimes have no successful outcome on this path. -/
noncomputable def walk (m : Memory) (va : Address) (mode : Memory.Access := .read) : Option Translation := do
  let p ← parseLayout FlagInputs.tableRows
  let start ← Entry.startFor mode va
  guard (p.size == 8 && p.grain == start.layout.grain && start.low.attrs.normal && !start.control.reverse &&
    start.base.outputSize == p.addressTop+1 && start.base.ap == 0 && !start.base.xn && !start.base.pxn)
  let memory := Loop.hardware m mode start
  let (upper,some leaf) ← Loop.oneOrTwo .eac1 (Loop.step start memory va) (Loop.initial start) | none
  guard (upper.ap == 0 && !upper.xn && !upper.pxn && leaf.level == p.highestLevel && leaf.bottom == some p.grain)
  let t1 ← upper.effective
  let d1 ← upper.word
  let t2 ← leaf.effective
  let d2 ← leaf.word
  return leafResult p va t1 t2 d1 d2

private theorem table_index (k : Page) (a : Address) (page : a.toNat / 4096 = k.number) :
    slotAddress regular root a 24 21 = root + 16 := by
  have index : a.toNat / 2097152 = k.number / 512 := by
    rw [← page,Nat.div_div_eq_div_mul]
  change (root ||| BitVec.ofNat 64 ((a.toNat / 2097152 % 16) * 8)) = root+16
  rw [index]
  cases k <;> decide +kernel

private theorem leaf_index (k : Page) (a : Address) (page : a.toNat / 4096 = k.number) :
    slotAddress regular last a 20 12 = k.location := by
  change (last ||| BitVec.ofNat 64 ((a.toNat / 4096 % 512) * 8)) = _
  rw [page]
  cases k <;> decide +kernel

private theorem fetch_leaf (m : Memory) (k : Page) : fetch m k.location = k.entry := by
  cases k
  · exact fetch_code _
  · exact fetch_low _
  · exact fetch_high _

def upperState (a : Address) (mode : Memory.Access) :=
  Loop.nextTable (Loop.afterFetch (Loop.initial Entry.startState) a mode (last ||| 3))

def leafState (k : Page) (a : Address) (mode : Memory.Access) := Loop.atLeaf (Loop.afterFetch (upperState a mode) a mode k.entry)

theorem policies (m : Memory) (k : Page) (a : Address) (page : a.toNat / 4096 = k.number) (mode : Memory.Access) :
    let body := Loop.step Entry.startState (Loop.hardware m mode Entry.startState) a
    let origin := Loop.initial Entry.startState
    let upper := upperState a mode
    let leaf := leafState k a mode
    Loop.oneOrTwo .eac1 body origin = some (upper,some leaf) ∧
    Loop.oneOrTwo .historical body origin = some (upper,none) ∧
    Loop.Repeats false body origin [upper,leaf] ∧ Loop.Repeats true body origin [upper] := by
  dsimp only
  have t1 : Loop.addressFor a (Loop.initial Entry.startState) = root+16 := table_index k a page
  have t2 : Loop.addressFor a (upperState a mode) = k.location := leaf_index k a page
  have word : fetch m (Loop.addressFor a (upperState a mode)) = k.entry := t2 ▸ fetch_leaf m k
  have leaf : k.entry = codeLeaf ∨ k.entry = lowLeaf ∨ k.entry = highLeaf := by cases k <;> simp [Page.entry]
  have first := Loop.first_step m mode a t1
  have second := Loop.second_step m mode a k.entry leaf word
  exact Loop.compare _ _ _ _ first rfl second rfl

theorem reached (m : Memory) (k : Page) (a : Address) (page : a.toNat / 4096 = k.number)
    (mode : Memory.Access := .read) :
    walk m a mode = some (leafResult regular a (root+16) k.location (last ||| 3) k.entry) := by
  have bound : a.toNat < 2^25 := by
    have hi : k.number ≤ 1057 := by cases k <;> decide
    omega
  let upper := upperState a mode
  have t1 : Loop.addressFor a (Loop.initial Entry.startState) = root+16 := table_index k a page
  have t2 : Loop.addressFor a upper = k.location := leaf_index k a page
  have two := (policies m k a page mode).1
  simp only [walk,parsed,Entry.start_selected mode a Entry.noExtensions bound,Option.bind_eq_bind,Option.bind_some,
    two]
  change some (leafResult regular a (Loop.addressFor a (Loop.initial Entry.startState)) (Loop.addressFor a upper)
    (last ||| 3) k.entry) = _
  rw [t1,t2]

private theorem page_frame (k : Page) : frameNumber regular k.entry = k.number := by cases k <;> decide +kernel

theorem identity (m : Memory) (k : Page) (a : Address) (page : a.toNat / 4096 = k.number)
    (lookup : Memory.Access := .read) :
    (walk m a lookup).map Translation.address = some a := by
  rw [reached m k a page lookup]
  change some (BitVec.ofNat 64 (frameNumber regular k.entry*4096 + a.toNat % 4096)) = some a
  rw [page_frame,← page]
  have eq : a.toNat / 4096 * 4096 + a.toNat % 4096 = a.toNat := by omega
  simp [eq]

theorem permissions (m : Memory) (k : Page) (a : Address) (page : a.toNat / 4096 = k.number) (mode : Memory.Access)
    (wxn : Bool) (lookup : Memory.Access := .read) :
    ((walk m a lookup).bind (fun leaf => Stage.Permission.execute leaf.rights wxn mode)) =
      some (if (match mode with | .read => true | .write => k != Page.code | .fetch => k == Page.code)
        then Stage.Permission.Fault.clear else Stage.Permission.Fault.denied (mode == .write)) := by
  rw [reached m k a page lookup]
  simp only [Option.bind_some,Stage.Permission.result]
  cases k <;> cases mode <;> cases wxn <;>
    simp [Stage.Permission.allowed,leafResult,Page.entry,regular,codeLeaf,lowLeaf,highLeaf]

theorem leaf_flags (m : Memory) (k : Page) (a : Address) (page : a.toNat / 4096 = k.number)
    (lookup : Memory.Access := .read) :
    (walk m a lookup).map (fun d => (d.accessFlag,d.guardPage)) = some (true,false) := by
  rw [reached m k a page lookup]
  cases k <;> rfl

theorem physical_reads (m : Memory) (k : Page) (a : Address) (page : a.toNat / 4096 = k.number)
    (lookup : Memory.Access := .read) :
    (walk m a lookup).map (fun d => (d.tableAddress,d.tableWord,d.leafAddress,d.leafWord)) =
      some (root+16,last ||| 3,k.location,k.entry) := by
  rw [reached m k a page lookup]
  rfl

end AslClosure.Ports.Tables
