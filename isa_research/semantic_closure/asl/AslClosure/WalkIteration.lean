import AslClosure.WalkSplit

namespace AslClosure.Ports.Tables.Loop
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

def ptw (access : Memory.Access) (n : Nat) : Read.Descriptor := ⟨access,⟨true,0,0⟩,true,false,false,n⟩

def normalBus (mem : Address → BitVec 64) (access : Memory.Access) : Services where
  stage2 := some false
  nvEffect := some false
  ptw n := some (ptw access n)
  physical a ns d := do
    guard (Entry.startState.low.attrs.normal && ns && d.ptw && !d.second && !d.s2fs1)
    return mem a

theorem hardware_eq (m : Memory) (access : Memory.Access) :
    hardware m access Entry.startState = normalBus (Tables.fetch m) access := by
  have p : Read.descriptor access false false = fun n => some (ptw access n) :=
    funext (Read.table_access access false false)
  unfold hardware normalBus
  rw [Stage.noStage2,Read.no_effect,p]

def bottomFor (f : State) := (3-f.level)*9+12
def indexFor (va : Address) (f : State) := physicalIndex va f.top (bottomFor f) 3
def addressFor (va : Address) (f : State) := f.base ||| indexFor va f

def afterFetch (f : State) (va : Address) (access : Memory.Access) (word : BitVec 64) : State :=
  { f with
    bottom := some (bottomFor f)
    index := some (indexFor va f)
    address := some (addressFor va f)
    nsAddress := some f.ns
    effective := some (addressFor va f)
    effectiveVA := some va
    access := some (ptw access f.level)
    word := some word }

theorem read_step (mem : Address → BitVec 64) (access : Memory.Access) (va : Address) (f : State)
    (normal : f.ns = true) :
    beforeRead.run (service Entry.startState (normalBus mem access) va) f =
      some (.next (afterFetch f va access (mem (addressFor va f)))) := by
  obtain ⟨n,top,base,ns,ap,xn,pxn,bot,idx,pa,addrns,eff,virt,acc,desc,stop⟩ := f
  cases normal
  rfl

def nextTable (read : State) : State :=
  {read with level := 3,top := 20,base := Tables.last,stop := some false}

theorem descend (mem : Address → BitVec 64) (access : Memory.Access) (va : Address) :
    let f := afterFetch (initial Entry.startState) va access (Tables.last ||| 3)
    afterRead.run (service Entry.startState (normalBus mem access) va) f = some (.next (nextTable f)) := by
  dsimp only
  change (some (Exit.next _) : Option (Exit State Unit)) = some (Exit.next _)
  congr 2
  congr 1
  change (0 ||| (if (last ||| 3).getLsbD 62 then 2 else 0) ||| (if (last ||| 3).getLsbD 61 then 1 else 0) : BitVec 2) = 0
  decide +kernel

theorem first_step (m : Memory) (access : Memory.Access) (va : Address)
    (atTable : addressFor va (initial Entry.startState) = Tables.root + 16) :
    step Entry.startState (hardware m access Entry.startState) va (initial Entry.startState) =
    some (nextTable (afterFetch (initial Entry.startState) va access (Tables.last ||| 3))) := by
  rw [hardware_eq]
  have read := read_step (Tables.fetch m) access va (initial Entry.startState) rfl
  rw [atTable,Tables.fetch_root] at read
  rw [execute_step _ _ _ _ _ read,descend]
  rfl

def atLeaf (f : State) : State := {f with stop := some true}

/-- All three physical page descriptors take the original level-3 terminal arm. -/
theorem finish_leaf (mem : Address → BitVec 64) (access : Memory.Access) (va : Address) (w : BitVec 64)
    (known : w = codeLeaf ∨ w = lowLeaf ∨ w = highLeaf) :
    let table := nextTable (afterFetch (initial Entry.startState) va access (Tables.last ||| 3))
    let leaf := afterFetch table va access w
    afterRead.run (service Entry.startState (normalBus mem access) va) leaf = some (.next (atLeaf leaf)) := by
  rcases known with rfl | rfl | rfl <;> rfl

theorem second_step (m : Memory) (access : Memory.Access) (va : Address) (w : BitVec 64)
    (known : w = codeLeaf ∨ w = lowLeaf ∨ w = highLeaf)
    (word : Tables.fetch m (addressFor va (nextTable (afterFetch (initial Entry.startState) va access (Tables.last ||| 3)))) = w) :
    let table := nextTable (afterFetch (initial Entry.startState) va access (Tables.last ||| 3))
    step Entry.startState (hardware m access Entry.startState) va table = some (atLeaf (afterFetch table va access w)) := by
  dsimp only
  rw [hardware_eq]
  have read := read_step (Tables.fetch m) access va (nextTable (afterFetch (initial Entry.startState) va access
    (Tables.last ||| 3))) rfl
  rw [word] at read
  rw [execute_step _ _ _ _ _ read,finish_leaf _ _ _ w known]
  rfl

end AslClosure.Ports.Tables.Loop
