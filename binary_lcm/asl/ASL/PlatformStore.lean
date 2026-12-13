import ASL.PlatformMemory

namespace BinaryLCM.ASL.Platform
open Offside BinaryLCM.Reference
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private structure ExtFrame where
  value : Option (BitVec 64) := none
  len : Option Nat := none
  unsigned : Option Bool := none

/-- Evaluate the source Zeros/Extend calls on the extracted bits, retaining
    the width checks and their zero/sign-extension distinction. -/
private def extendBits (value : Address) (len shift : Nat) (u : Bool) : Option Address := do
  let .bits width zeros ← StaticHelpers.sourceCall "Zeros" [.num shift] | none
  guard (width == shift)
  let bits := value.extractLsb' 0 len ++ BitVec.ofNat shift zeros
  PlatformArithmetic.extend bits 64 u

private theorem extendBits_61_3 (w : Address) : extendBits w 61 3 true = some (w <<< 3) := by
  rw [extendBits,StaticHelpers.call_eq]
  change PlatformArithmetic.extend (w.extractLsb' 0 61 ++ 0#3) 64 true = _
  rw [PlatformArithmetic.extend_eq _ _ _ (by decide) (by decide)]
  congr 1
  change w.extractLsb' 0 61 ++ 0#3 = w <<< 3
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append (w.extractLsb' 0 61) (0#3)]
  simp [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.extractLsb'_toNat]
  omega

private def extendService (state : State) (r : Register) (ext : String) (shift : Nat)
    (getX : State → Register → Option Address) : Service ExtFrame Address where
  condition _ _ := none
  «matches» ts pat _ := do
    let ["exttype"] := ts | none
    let [name] := pat | none
    return ext == name
  atom ts f := do
    match ts with
    | ["assert","shift",">","=",lo,"&","&","shift","<","=",hi] =>
      let l ← Lexer.decimal lo
      let h ← Lexer.decimal hi
      guard (l ≤ shift && shift ≤ h)
      return .next f
    | ["bits","(","N",")","val","=","X","[","reg","]"] =>
      return .next { f with value := some (← getX state r) }
    | ["boolean","unsigned"] => return .next {f with unsigned := none}
    | ["integer","len"] => return .next {f with len := none}
    | ["unsigned","=",b] =>
      guard (b == "TRUE" || b == "FALSE")
      return .next {f with unsigned := some (b == "TRUE")}
    | ["len","=",n] => return .next {f with len := some (← Lexer.decimal n)}
    | ["len","=","Min","(","len",",","N","-","shift",")"] =>
      return .next {f with len := some (← PlatformArithmetic.minimum (← f.len) (64-shift))}
    | ["return","Extend","(","val","<","len","-","1",":","0",">",":","Zeros","(","shift",")",",",
       "N",",","unsigned",")"] =>
      let value ← f.value
      let len ← f.len
      guard (len + shift ≤ 64 && 0 < len)
      return .returned f (← extendBits value len shift (← f.unsigned))
    | _ => none

def extendReg (s : State) (r : Register) (ext : String) (shift : Nat) : Option Address := do
  let p ← extendPath
  let .returned _ w ← p.run (extendService s r ext shift (fun a i => readRegister a i 64)) {} | none
  pure w

theorem extendReg_ux3 (s : State) (r : Register) :
    extendReg s r "ExtendType_UXTX" 3 = some (s.readX r <<< 3) := by
  rw [extendReg,extend_parsed]
  have hx : (fun a r => readRegister a r 64) = (fun a r => some (a.readX r)) :=
    funext fun s => funext (readRegister64_eq s)
  rw [hx]
  simp [extendCode,Code.run,extendService,Lexer.decimal,guard,PlatformArithmetic.minimum_eq,extendBits_61_3]

private structure StrFrame where
  arch : State
  offset : Option Address := none
  address : Option Address := none
  data : Option Address := none
  wbUnknown : Option Bool := none
  rtUnknown : Option Bool := none

private def strService (env : Local.Env)
    (extReg : State → Register → String → Nat → Option Address)
    (getX : State → Register → Option Address)
    (write : Reference.Memory → Address → Address → Option Reference.Memory) : Service StrFrame Unit where
  condition ts f := do
    match ts with
    | ["HaveMTEExt","(",")"] => Configuration.boolResult .mte
    | ["memop","=","=",op,"&","&","wback","&","&","n","=","=","t","&","&","n","!","=",k] =>
      let m ← enumParam env "memop"
      let wb ← flagParam env "wback"
      let n ← numParam env "n"
      let t ← numParam env "t"
      return m == op && wb && n == t && n != (← Lexer.decimal k)
    | ["n","=","=",k] => return (← numParam env "n") == (← Lexer.decimal k)
    | ["!","postindex"] => return !(← flagParam env "postindex")
    | ["rt_unknown"] => f.rtUnknown
    | ["wback"] => flagParam env "wback"
    | _ => none
  «matches» ts pat _ := do
    let ["memop"] := ts | none
    let [name] := pat | none
    return (← enumParam env "memop") == name
  atom ts f := do
    match ts with
    | ["bits","(","64",")","offset","=","ExtendReg","(","m",",","extend_type",",","shift",")"] =>
      let offset ← extReg f.arch (← regParam env "m") (← enumParam env "extend_type") (← numParam env "shift")
      return .next {f with offset := some offset}
    | ["bits","(","64",")","address"] => return .next {f with address := none}
    | ["bits","(","datasize",")","data"] => return .next {f with data := none}
    | ["boolean","wb_unknown","=","FALSE"] => return .next {f with wbUnknown := some false}
    | ["boolean","rt_unknown","=","FALSE"] => return .next {f with rtUnknown := some false}
    | ["address","=","X","[","n","]"] =>
      return .next {f with address := some (← getX f.arch (← regParam env "n"))}
    | ["address","=","address","+","offset"] =>
      return .next {f with address := some ((← f.address) + (← f.offset))}
    | ["data","=","X","[","t","]"] =>
      guard ((← numParam env "datasize") == 64)
      return .next {f with data := some (← getX f.arch (← regParam env "t"))}
    | ["Mem","[","address",",","datasize","DIV",den,",","acctype","]","=","data"] =>
      let divisor ← Lexer.decimal den
      guard (0 < divisor && (← numParam env "datasize") / divisor == 8)
      guard ((← enumParam env "acctype") == "AccType_NORMAL")
      let memory ← write f.arch.mem (← f.address) (← f.data)
      return .next {f with arch := {f.arch with mem := memory}}
    | _ => none

def runSTR (env : Local.Env) (s : State) : Option State := do
  let p ← strPath
  let .next t ← p.run (strService env extendReg (fun a i => readRegister a i 64) memWrite) ⟨s,none,none,none,none,none⟩ | none
  pure t.arch.advance

/-- The expression used by the Arm source for this register-offset store. -/
def storeAddress (s : State) := s.readX 4 + (s.readX 0 <<< 3)

theorem str_34 (s : State) (ha : aligned (storeAddress s) 8 = true)
    (hp : fitsPA (storeAddress s) 8 = true) (hw : s.mem.accessible .write (storeAddress s) 8 = true) :
    runSTR (Local.frozenEnv 34) s = some ((s.store64 (storeAddress s) (s.readX 11)).advance) := by
  rw [runSTR,str_parsed]
  have hx : (fun a r => readRegister a r 64) = (fun a r => some (a.readX r)) :=
    funext fun s => funext (readRegister64_eq s)
  rw [hx]
  have off := extendReg_ux3 s 0#5
  have hm := memWrite_eq s.mem (storeAddress s) (s.readX 11) ha hp hw
  -- Static Decode locals determine all branches before/after the data access.
  -- Keep lookup/evaluation in the source interpreter and reduce the numeral operands.
  have reg_m : regParam (Local.frozenEnv 34) "m" = some 0 := rfl
  have reg_n : regParam (Local.frozenEnv 34) "n" = some 4 := rfl
  have reg_t : regParam (Local.frozenEnv 34) "t" = some 11 := rfl
  have num_n : numParam (Local.frozenEnv 34) "n" = some 4 := rfl
  have num_t : numParam (Local.frozenEnv 34) "t" = some 11 := rfl
  have shift : numParam (Local.frozenEnv 34) "shift" = some 3 := rfl
  have width : numParam (Local.frozenEnv 34) "datasize" = some 64 := rfl
  have ty : enumParam (Local.frozenEnv 34) "extend_type" = some "ExtendType_UXTX" := rfl
  have op : enumParam (Local.frozenEnv 34) "memop" = some "MemOp_STORE" := rfl
  have access : enumParam (Local.frozenEnv 34) "acctype" = some "AccType_NORMAL" := rfl
  have wb : flagParam (Local.frozenEnv 34) "wback" = some false := rfl
  have post : flagParam (Local.frozenEnv 34) "postindex" = some false := rfl
  unfold storeAddress at hm ⊢
  have hmem : memWrite s.mem (s.readX 4#5 + (s.readX 0#5 <<< 3)) (s.readX 11#5) =
      some (s.mem.write64 (s.readX 4#5 + (s.readX 0#5 <<< 3)) (s.readX 11#5)) := hm
  simp [strCode,Code.run,strService,reg_m,reg_n,reg_t,num_n,num_t,shift,width,ty,op,access,wb,post,
    Lexer.decimal,guard,off,hmem,State.store64,Configuration.noMTE]


def exec (d : Decoded) (env : Local.Env) (s : State) : Option State :=
  if d.file == "str_reg_gen.xml" then runSTR env s
  else if d.file == "ret.xml" then runRET env s else none

theorem exec_40_project (d : Decoded) (file : d.file = "ret.xml") (s : BinaryLCM.Cpu) :
    exec d (Local.frozenEnv 40) (project s) =
      some (project (Arm64.execInstPure (BinaryLCM.instruction 40) s)) := by
  simp only [exec,file]; exact ret_40_project s

theorem exec_34_project (d : Decoded) (file : d.file = "str_reg_gen.xml") (s : BinaryLCM.Cpu)
    (i : Fin 512) (ea : s.readReg64 (.gpr 4) + (s.readReg64 (.gpr 0) <<< 3) = slot i)
    (hw : s.mem.canWrite (slot i) 8 = true) :
    exec d (Local.frozenEnv 34) (project s) =
      some (project (Arm64.execInstPure (BinaryLCM.instruction 34) s)) := by
  have he : storeAddress (project s) = slot i := ea
  have hav : (project s).mem.accessible .write (slot i) 8 = true :=
    (accessible_write_project s.mem _ _).trans hw
  rw [exec,file]
  change runSTR _ _ = _
  rw [str_34 _ (he ▸ (slotPlatform i).1) (he ▸ (slotPlatform i).2) (he ▸ hav)]
  have hw' : s.mem.canWrite (s.readReg64 (.gpr 4) + (s.readReg64 (.gpr 0) <<< 3)) 8 = true :=
    ea ▸ hw
  change _ = some (project (if !s.mem.canWrite (s.readReg64 (.gpr 4) + (s.readReg64 (.gpr 0) <<< 3)) 8
    then s.setStatus (.Exception "permission fault") else
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr 4) + (s.readReg64 (.gpr 0) <<< 3))
        (s.readReg64 (.gpr 11)))).advancePC))
  rw [hw']
  change _ = some (project ((s.setMem (s.mem.write64 _ _)).advancePC))
  rw [project_advance,project_store64]
  rfl

end BinaryLCM.ASL.Platform
