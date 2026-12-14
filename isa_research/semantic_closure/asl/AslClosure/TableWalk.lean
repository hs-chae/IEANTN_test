import AslClosure.WalkDispatch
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
  let level := start.layout.level
  let bottom := (p.highestLevel-level)*start.layout.stride + start.layout.grain
  let t1 := slotAddress p start.base.address va start.base.top bottom
  let d1 := fetch m t1
  guard (d1.extractLsb' 0 2 == 3 && level+1 == p.highestLevel && d1.extractLsb' 59 5 == 0)
  let base := BitVec.ofNat 64 ((frameNumber p d1)*2^p.grain)
  let t2 := slotAddress p base va (bottom-1) p.grain
  let d2 := fetch m t2
  guard (d2.extractLsb' 0 2 == 3)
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

private theorem table_base : BitVec.ofNat 64 (frameNumber regular (last ||| 3)*4096) = last := by decide +kernel

private theorem fetch_leaf (m : Memory) (k : Page) : fetch m k.location = k.entry := by
  cases k
  · exact fetch_code _
  · exact fetch_low _
  · exact fetch_high _

theorem reached (m : Memory) (k : Page) (a : Address) (page : a.toNat / 4096 = k.number)
    (mode : Memory.Access := .read) :
    walk m a mode = some (leafResult regular a (root+16) k.location (last ||| 3) k.entry) := by
  have bound : a.toNat < 2^25 := by
    have hi : k.number ≤ 1057 := by cases k <;> decide
    omega
  rw [walk,parsed]
  simp only [Option.bind_eq_bind,Option.bind_some,Entry.start_selected mode a Entry.noExtensions bound]
  change (do
    guard true
    let d1 := fetch m (slotAddress regular root a 24 21)
    guard ((d1.extractLsb' 0 2 == 3) && true && (d1.extractLsb' 59 5 == 0))
    let loc := slotAddress regular (BitVec.ofNat 64 (frameNumber regular d1 * 4096)) a 20 12
    let d2 := fetch m loc
    guard (d2.extractLsb' 0 2 == 3)
    return leafResult regular a (slotAddress regular root a 24 21) loc d1 d2 : Option Translation) = _
  rw [table_index k a page]
  simp only [fetch_root,table_base,leaf_index k a page,fetch_leaf,Bool.and_true]
  cases k <;> rfl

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
