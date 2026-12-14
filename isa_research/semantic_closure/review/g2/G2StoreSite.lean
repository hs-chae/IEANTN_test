import G2StoreMemory
import G2Sites

namespace G2Review
open Arm64 BinaryLCM BinaryLCM.Reference BinaryLCM.ASL BinaryLCM.ASL.Offside LCMClosure

set_option maxHeartbeats 8000000
set_option maxRecDepth 65000

open Lean Elab Tactic in
elab "reduceSTR" : tactic => do
  let name := mkIdent ((Name.num `_private.ASL.PlatformStore 0) ++ `BinaryLCM.ASL.Platform.strService)
  evalTactic (← `(tactic| simp [Platform.strCode,Code.run,$name:ident,Lexer.decimal,guard,Platform.Configuration.noMTE, *]))

open Platform in
theorem str_failure (s : Reference.State) (fail : memWrite s.mem (storeAddress s) (s.readX 11) = none) :
    runSTR (Local.frozenEnv 34) s = none := by
  rw [runSTR,str_parsed]
  have read : (fun a r => readRegister a r 64) = (fun a r => some (a.readX r)) :=
    funext fun a => funext (readRegister64_eq a)
  rw [read]
  have off := extendReg_ux3 s 0#5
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
  have hmem : memWrite s.mem (s.readX 4#5 + (s.readX 0#5 <<< 3)) (s.readX 11#5) = none := fail
  reduceSTR

open Platform in
theorem str_execution (s : Reference.State) :
    runSTR (Local.frozenEnv 34) s =
      if aligned (storeAddress s) 8 && fitsPA (storeAddress s) 8 && s.mem.accessible .write (storeAddress s) 8
      then some ((s.store64 (storeAddress s) (s.readX 11)).advance) else none := by
  split
  next ok =>
    obtain ⟨alignPA,perm⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨al,pa⟩ := Bool.and_eq_true_iff.mp alignPA
    exact str_34 s al pa perm
  next bad =>
    apply str_failure
    rw [write_total,ite_eq_right bad]

/-- Actual XML decode dispatch on the physical store word. The PC and target
    address may vary independently. The fall-through passes both fetch and data guards. -/
theorem fetched_store (s : Reference.State) (raw : s.mem.fetch32 s.pc = loadedWord 34) :
    AslClosure.tick s = if FetchAllowed s then
      if Platform.aligned (Platform.storeAddress s) 8 && Platform.fitsPA (Platform.storeAddress s) 8 &&
          s.mem.accessible .write (Platform.storeAddress s) 8
      then some ((s.store64 (Platform.storeAddress s) (s.readX 11)).advance) else none
      else none := by
  let i : Fin 41 := 34
  obtain ⟨d,_,hd,_,_,_,_⟩ := xml_decode_parameters i
  have dec := (XMLChecks.all_sites i).symm.trans hd
  have file : d.file = CoreLanguage.fileAt i := by simpa [dec] using CoreLanguage.files_checked i
  change d.file = "str_reg_gen.xml" at file
  have selected := executeWord_at i d dec s Platform.exec
  change executeWord Platform.exec (loadedWord 34) s = _ at selected
  rw [source_tick,raw,selected]
  have nonMul : isMultiply "str_reg_gen.xml" = false := by decide
  have platform : isPlatform "str_reg_gen.xml" = true := by decide
  simp only [dispatch,file,nonMul,platform,Bool.false_eq_true,ite_false,ite_true,Platform.exec,beq_self_eq_true]
  change (if FetchAllowed s then Platform.runSTR (Local.frozenEnv 34) s else none) = _
  rw [str_execution]

#print axioms str_failure
#print axioms fetched_store
end G2Review
