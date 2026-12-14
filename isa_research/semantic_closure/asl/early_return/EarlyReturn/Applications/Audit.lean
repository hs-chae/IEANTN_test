import EarlyReturn.Applications.Results
import Lean
open Lean Elab Command

private partial def walk (e : Environment) (q : List Name) (seen : NameSet) : NameSet :=
  match q with
  | [] => seen
  | n::xs => if seen.contains n then walk e xs seen else
    let ds := match e.find? n with
      | some c => match c.value? true with | some v => v.getUsedConstants.toList | none => []
      | none => []
    walk e (ds ++ xs) (seen.insert n)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 32000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let numTargets := [``EarlyReturn.Applications.Unpack.wrapper,``EarlyReturn.Applications.Unpack.execute,
    ``EarlyReturn.Applications.Unpack.returned,``EarlyReturn.interpreted,``EarlyReturn.original,
    ``SemanticFPInput.rowsFPUnpackBase,``SemanticFPInput.rowsFPUnpack]
  let foldTargets := [``EarlyReturn.Applications.Folded.port,``EarlyReturn.Applications.Folded.read,
    ``EarlyReturn.Applications.Folded.source,``EarlyReturn.interpreted,``BinaryLCM.ASL.Platform.readXPath,``FreshFP.optional]
  for (root,targets) in [(``EarlyReturn.Applications.Image.«OriginalClosure.NormalAddMachine.step»,numTargets),
      (``EarlyReturn.Applications.Image.«OriginalClosure.NormalVectorMachine.step»,numTargets),
      (``EarlyReturn.Applications.Image.«OriginalClosure.TinyWorkload.process»,numTargets),
      (``EarlyReturn.Applications.Image.«FreshFP.nuExecution»,foldTargets),(``EarlyReturn.Applications.Image.«FreshFP.finished»,foldTargets),
      (``EarlyReturn.Applications.strict_nu,[``EarlyReturn.Applications.Unpack.returned_eq,``OriginalClosure.NormalAddMachine.strict_return]),
      (``EarlyReturn.Applications.vector_fftw,[``EarlyReturn.Applications.Unpack.returned_eq,``OriginalClosure.NormalVectorMachine.polynomial]),
      (``EarlyReturn.Applications.scalar_fftw,[``EarlyReturn.Applications.Unpack.returned_eq,``OriginalClosure.TinyWorkload.scalar_result]),
      (``EarlyReturn.Applications.folded_nu_value,[``EarlyReturn.Applications.Folded.port_eq,``FreshFP.nuD0]),
      (``EarlyReturn.Applications.folded_fftw_values,[``EarlyReturn.Applications.Folded.port_eq,``FreshFP.fftwCoefficients])] do
    let seen := walk env [root] {}
    for target in targets do
      unless seen.contains target do throwError "missing {root} → {target}"
      logInfo m!"VALUE {root} -> {target}"
  for n in [``EarlyReturn.Applications.Unpack.terminals,``EarlyReturn.Applications.Unpack.returned_eq,``EarlyReturn.Applications.Unpack.execute_eq,
      ``EarlyReturn.Applications.Unpack.wrapper_eq,``EarlyReturn.Applications.Folded.source_eq,``EarlyReturn.Applications.Folded.permitted,
      ``EarlyReturn.Applications.Folded.rejected,``EarlyReturn.Applications.Folded.port_eq,``EarlyReturn.Applications.strict_nu,
      ``EarlyReturn.Applications.vector_fftw,``EarlyReturn.Applications.scalar_fftw,``EarlyReturn.Applications.folded_nu_value,``EarlyReturn.Applications.folded_fftw_values] do
    let axs ← collectAxioms n
    unless axs.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "extra axioms for {n}: {axs}"
    logInfo m!"AXIOMS {n}: {axs}"
