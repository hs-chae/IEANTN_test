import Instance
open Lean in
run_cmd do
  let env ← getEnv
  for root in [``fromDusart, ``Propagate.original] do
    let mut seen : NameSet := {}
    let mut todo : List Name := [root]
    repeat
      match todo with
      | [] => break
      | x::xs =>
        todo := xs
        if seen.contains x then continue
        seen := seen.insert x
        if let some info := env.find? x then
          for y in info.getUsedConstantsAsSet do
            unless seen.contains y do todo := y :: todo
    for dep in [``Propagate.quantitative, ``Propagate.margin, ``Propagate.budget, ``deliver,
        ``LcmDev.Criterion.mk',
        ``LcmDev.prod_epsilon_le, ``LcmDev.prod_epsilon_ge] do
      unless seen.contains dep do throwError "missing {dep}"
      logInfo m!"ACTIVE {root} {dep}"
    if seen.contains ``LcmDev.L_not_HA_of_ge then throwError "old terminal proof"

    for dep in [`LcmDev.Criterion.weighted, `LcmDev.Criterion.unchanged,
        ``LcmDev.Criterion.σnorm_M_ge_σnorm_L'_mul] do
      if seen.contains dep then logInfo m!"AGENT {root} {dep}"
