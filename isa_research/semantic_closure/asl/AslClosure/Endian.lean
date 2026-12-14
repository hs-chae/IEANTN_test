import AslClosure.ControlReg

namespace AslClosure.Legacy.Endian
open BinaryLCM.ASL
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
attribute [local irreducible] Ports.readField

noncomputable def profile (using32 : Bool) : Inputs :=
  ⟨using32,some 0,none,Ports.readField Ports.userBanks 0 "E0E",Ports.readField Ports.userBanks 0 "EE"⟩

noncomputable def runWith (inputs : Bool → Inputs) : Option Bool := do
  let r ← readRules
  guard (conditionRules && usesBody "BigEndian")
  let u ← BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult» .using32 {}
  execute r (← body) (state (inputs u) (← readLevels elSource.val))

theorem runWith_result (inputs : Bool → Inputs) :
    runWith inputs = execute standard plan (state (inputs false) levelBindings) := by
  simp only [runWith,read_checked,condition_rules_checked,dispatch,body_loaded,levels_loaded,
    BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult».corresponds,
    Platform.Configuration.using64]
  rfl

noncomputable def sourced : Option Bool := runWith profile

private theorem selectEL0 (e0e ee : Option Bool) :
    runWith (fun u => ⟨u,some 0,none,e0e,ee⟩) = e0e :=
  (runWith_result (fun u => ⟨u,some 0,none,e0e,ee⟩)).trans (el0_only e0e none ee)

private theorem configurationBit : Ports.readField Ports.userBanks 0 "E0E" = some false :=
  (Ports.user_field Ports.userBanks "E0E").trans
    (show Ports.fieldBit Ports.layoutTable "SCTLR_EL1" false Ports.userBanks.el1 "E0E" = some false from rfl)

theorem profile_result : sourced = some false :=
  (selectEL0 (Ports.readField Ports.userBanks 0 "E0E") (Ports.readField Ports.userBanks 0 "EE")).trans configurationBit

theorem sourced_equal : sourced = BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.bigEndian» := by
  exact profile_result.trans ((BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.bigEndian».corresponds.trans
    Platform.bigEndian_eq).symm)

end AslClosure.Legacy.Endian
