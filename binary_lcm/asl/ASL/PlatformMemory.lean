import ASL.PlatformReturn
import ASL.PlatformArithmetic
import ASL.PlatformTranslation
import ASL.MemoryFrame

/-! Platform instantiation of the ASL physical-memory and translation boundary.
    The single PE uses little-endian normal, nonshareable memory with no tags.
    Virtual addresses used by the routine are translated to equal physical
    addresses in the non-secure 48-bit address space. The translation result
    is faulting on any disallowed byte or if the interval exceeds that space. -/
namespace BinaryLCM.ASL.Platform
open Offside BinaryLCM.Reference
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def aligned (a : Address) (n : Nat) := a.toNat == n * (a.toNat / n)
def alignmentFromSource (a : Address) (n : Nat) := (PlatformArithmetic.align a n).map (a == ·)

theorem alignmentFromSource_eq (a : Address) (n : Nat) (h : 0 < n) :
    alignmentFromSource a n = some (aligned a n) := PlatformArithmetic.align_compare a n h

set_option maxRecDepth 8192 in
theorem slotPlatform : ∀ i : Fin 512, aligned (slot i) 8 = true ∧ fitsPA (slot i) 8 = true :=
  by decide +kernel
theorem sitePlatform : ∀ i : Fin 41, aligned (site i) 4 = true ∧ fitsPA (site i) 4 = true :=
  by decide +kernel

private def accessDescriptor (m : Reference.Memory.Access) : Option Reference.Memory.Access := do
  let label := if m == .fetch then "AccType_IFETCH" else "AccType_NORMAL"
  let result ← PlatformArithmetic.accessKind label
  guard (result == label)
  pure m

private theorem accessDescriptor_eq (m : Reference.Memory.Access) : accessDescriptor m = some m := by
  simp [accessDescriptor,PlatformArithmetic.accessKind_eq,guard]

private structure SingleFrame where
  mem : Reference.Memory
  desc : Option Descriptor := none
  direction : Option Bool := none
  accessDesc : Option Reference.Memory.Access := none
  value : Option (BitVec 64) := none

private def sizeSet (n : Nat) : Tokens → Option Bool
  | ["size","IN","{",a,",",b,",",c,",",d,",",e,"}"] => do
    let ns ← [a,b,c,d,e].mapM Lexer.decimal
    return ns.contains n
  | _ => none

private def singleService (desc : Descriptor) (n : Nat) (al : Bool)
    (mode : Reference.Memory.Access) (descriptor : Option Reference.Memory.Access) : Service SingleFrame (Option (BitVec 64)) where
  condition ts f := do
    match ts with
    | ["IsFault","(","memaddrdesc",")"] => return (← f.desc).fault
    | ["memaddrdesc.memattrs.shareable"] => return (← f.desc).shareable
    | ["HaveMTEExt","(",")"] => Configuration.boolResult .mte
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["assert","address","=","=","Align","(","address",",","size",")"] =>
      guard al; return .next f
    | "assert" :: cond => guard (← sizeSet n cond); return .next f
    | ["AddressDescriptor","memaddrdesc"] => return .next { f with desc := none }
    | ["bits","(","size","*","8",")","value"] => return .next { f with value := none }
    | ["iswrite","=",dir] =>
      let b ← if dir == "TRUE" then some true else if dir == "FALSE" then some false else none
      return .next { f with direction := some b }
    | ["memaddrdesc","=","AArch64.TranslateAddress","(","address",",","acctype",",","iswrite",
       ",","wasaligned",",","size",")"] =>
      guard ((← f.direction) == (mode == .write))
      return .next { f with desc := some desc }
    | ["accdesc","=","CreateAccessDescriptor","(","acctype",")"] =>
      return .next { f with accessDesc := some (← descriptor) }
    | ["_Mem","[","memaddrdesc",",","size",",","accdesc","]","=","value"] =>
      let desc ← f.desc
      guard ((← f.accessDesc) == .write && n == 8)
      return .next { f with mem := f.mem.write64 desc.address (← f.value) }
    | ["value","=","_Mem","[","memaddrdesc",",","size",",","accdesc","]"] =>
      let desc ← f.desc
      guard ((← f.accessDesc) == .fetch && n == 4)
      return .next { f with value := some ((f.mem.fetch32 desc.address).zeroExtend 64) }
    | ["return","value"] => return .returned f (some (← f.value))
    | ["return"] => return .returned f none
    | _ => none

def singleWrite (m : Reference.Memory) (a : Address) (v : BitVec 64) : Option Reference.Memory := do
  let p ← memSingleWritePath
  let desc ← translated m a 8 .write
  let al ← alignmentFromSource a 8
  let .returned f none ← p.run (singleService desc 8 al .write (accessDescriptor .write))
    {mem := m,value := some v} | none
  pure f.mem

def fetch (s : State) : Option (BitVec 32) := do
  let p ← memSingleReadPath
  let desc ← translated s.mem s.pc 4 .fetch
  let al ← alignmentFromSource s.pc 4
  let .returned _ (some v) ← p.run (singleService desc 4 al .fetch (accessDescriptor .fetch))
    {mem := s.mem} | none
  pure (v.truncate 32)

theorem singleWrite_eq (m : Reference.Memory) (a : Address) (v : BitVec 64)
    (ha : aligned a 8 = true) (hp : fitsPA a 8 = true)
    (hw : m.accessible .write a 8 = true) : singleWrite m a v = some (m.write64 a v) := by
  rw [singleWrite,memSingleWrite_parsed,alignmentFromSource_eq _ _ (by decide),ha,translated_eq,accessDescriptor_eq]
  have hd : stage1 m a 8 .write = ⟨a,false,false⟩ := by simp [stage1,hp,hw]
  rw [hd]; rfl

theorem fetch_eq (s : State) (ha : aligned s.pc 4 = true) (hp : fitsPA s.pc 4 = true)
    (hx : s.mem.accessible .fetch s.pc 4 = true) : fetch s = some (s.mem.fetch32 s.pc) := by
  rw [fetch,memSingleRead_parsed,alignmentFromSource_eq _ _ (by decide),ha,translated_eq,accessDescriptor_eq]
  have hd : stage1 s.mem s.pc 4 .fetch = ⟨s.pc,false,false⟩ := by simp [stage1,hp,hx]
  rw [hd]
  change some (((s.mem.fetch32 s.pc).zeroExtend 64).truncate 32) = _
  simp

theorem fetch_at {s : BinaryLCM.Cpu} (i : Fin 41) (im : CodeImage s.mem) (hp : s.pc = site i) :
    fetch (project s) = some (loadedWord i) := by
  have hpc : (project s).pc = site i := hp
  have he : (project s).mem.accessible .fetch (site i) 4 = true :=
    (accessible_fetch_project s.mem _ _).trans (im.exec i)
  rw [fetch_eq _ (hpc ▸ (sitePlatform i).1) (hpc ▸ (sitePlatform i).2) (hpc ▸ he),hpc]
  change some ((projectMemory s.mem).fetch32 (site i)) = _
  rw [load32_project,im.words]

private structure AlignVars where
  aligned : Option Bool := none
  check : Option Bool := none
  atomic : Option Bool := none
  ordered : Option Bool := none
  vector : Option Bool := none

private def classSet (mode : String) (rhs : Tokens) : Option Bool := do
  let "acctype" :: "IN" :: "{" :: rest := rhs | none
  guard (rest.getLast? == some "}")
  let ns ← (rest.dropLast.splitOn ",").mapM fun ts => do
    let [x] := ts | none
    pure x
  pure (ns.contains mode)

private def alignService (al : Bool) (mode : String) : Service AlignVars Bool where
  condition ts f := do
    match ts with
    | ["SCTLR","[","]",".A","=","=","'1'"] => return Configuration.userPE.alignmentCheck
    | ["check","&","&","!","aligned"] => return (← f.check) && !(← f.aligned)
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["aligned","=","(","address","=","=","Align","(","address",",","alignment",")",")"] =>
      return .next {f with aligned := some al}
    | "atomic" :: "=" :: rhs => return .next {f with atomic := some (← classSet mode rhs)}
    | "ordered" :: "=" :: rhs => return .next {f with ordered := some (← classSet mode rhs)}
    | ["vector","=","acctype","=","=",name] => return .next {f with vector := some (mode == name)}
    | ["check","=","TRUE"] => return .next {f with check := some true}
    | ["return","aligned"] => return .returned f (← f.aligned)
    | _ => none

def checkAlignment (a : Address) (size : Nat) (kind : String) : Option Bool := do
  let p ← alignPath
  let al ← alignmentFromSource a size
  let .returned _ r ← p.run (alignService al kind) {} | none
  pure r

theorem checkAlignment8_eq (a : Address) (h : aligned a 8 = true) :
    checkAlignment a 8 "AccType_NORMAL" = some true := by rw [checkAlignment,align_parsed,alignmentFromSource_eq _ _ (by decide),h]; rfl

private def endianService : Service (Option Bool) Bool where
  condition ts _ := do
    match ts with
    | ["UsingAArch32","(",")"] => Configuration.boolResult .using32
    | ["PSTATE.EL","=","=",el] => pure (el == "EL0")
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["boolean","bigend"] => return .next none
    | ["bigend","=","(","SCTLR","[","]",".E0E","!","=","'0'",")"] => return .next (some Configuration.userPE.e0e)
    | ["return","bigend"] => return .returned f (← f)
    | _ => none

def bigEndian : Option Bool := do
  let p ← endianPath
  let .returned _ r ← p.run endianService none | none
  pure r

theorem bigEndian_eq : bigEndian = some false := by rw [bigEndian,endian_parsed]; rfl

private structure StoreFrame where
  mem : Reference.Memory
  value : BitVec 64
  direction : Option Bool := none
  aligned : Option Bool := none
  atomic : Option Bool := none

private def memService (a : Address) (n : Nat) (mode : String)
    (endian : Option Bool) (check : Option Bool)
    (write : Reference.Memory → Address → BitVec 64 → Option Reference.Memory) : Service StoreFrame Unit where
  condition ts f := do
    match ts with
    | ["(","HaveNV2Ext","(",")","&","&","acctype","=","=","AccType_NV2REGISTER","&","&","SCTLR_EL2.EE",
       "=","=","'1'",")","|","|","BigEndian","(",")"] => do
      let ext ← Configuration.boolResult .nv2
      guard (!ext); endian
    | ["size","!","=",x,"|","|","!","(","acctype","IN","{",y,",",z,"}",")"] =>
      return (n != (← Lexer.decimal x)) || !(mode == y || mode == z)
    | ["!","atomic"] => return !(← f.atomic)
    | ["size","=","=",x,"&","&","acctype","IN","{",y,",",z,"}"] =>
      return (n == (← Lexer.decimal x)) && (mode == y || mode == z)
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["boolean","iswrite","=","TRUE"] => return .next { f with direction := some true }
    | ["aligned","=","AArch64.CheckAlignment","(","address",",","size",",","acctype",",","iswrite",")"] =>
      guard (← f.direction); return .next { f with aligned := some (← check) }
    | ["atomic","=","aligned"] => return .next { f with atomic := some (← f.aligned) }
    | ["AArch64.MemSingle","[","address",",","size",",","acctype",",","aligned","]","=","value"] =>
      guard (n == 8 && mode == "AccType_NORMAL" && (← f.aligned))
      return .next { f with mem := ← write f.mem a f.value }
    | ["return"] => return .returned f ()
    | _ => none

def memWrite (m : Reference.Memory) (a : Address) (v : BitVec 64) : Option Reference.Memory := do
  let p ← memWritePath
  let .returned t _ ← p.run (memService a 8 "AccType_NORMAL" bigEndian (checkAlignment a 8 "AccType_NORMAL") singleWrite)
    { mem := m, value := v } | none
  pure t.mem

theorem memWrite_eq (m : Reference.Memory) (a : Address) (v : BitVec 64)
    (ha : aligned a 8 = true) (hp : fitsPA a 8 = true)
    (hw : m.accessible .write a 8 = true) : memWrite m a v = some (m.write64 a v) := by
  rw [memWrite,memWrite_parsed,bigEndian_eq]
  rw [checkAlignment8_eq a ha]
  have hs := singleWrite_eq m a v ha hp hw
  generalize h0 : m.write64 a v = out at hs ⊢
  let put : Reference.Memory → Address → BitVec 64 → Option Reference.Memory := singleWrite
  change (do
    let __x ← Code.run (memService a 8 "AccType_NORMAL" (some false) (some true) put)
      {mem := m,value := v} memWriteCode
    let .returned t _ := __x | none
    return t.mem) = _

  simp [memWriteCode,Code.run,memService,Lexer.decimal,put,hs,guard,Configuration.noNV2]

end BinaryLCM.ASL.Platform
