import OriginalClosure.FirstReadback
import OriginalClosure.RawAddObservation
import RawExceptional
import OriginalClosure.ValueAudit

namespace OriginalClosure.RawAddWorkloads
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let nu := `OriginalClosure.RawAddWorkloads
  let fft := `OriginalClosure.RawAddFFT
  let flag := `OriginalClosure.StrictFlagHistory
  let mark (root : Name) (uses : List Name) := do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom in {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
    OriginalClosure.ValueAudit.requirePaths root uses []
  mark (nu ++ `scalar_outcome) [nu ++ `scalar_action,`RawAdd.raw_total,`RawAdd.scalar_result]
  mark (nu ++ `vector_outcome) [`RawAdd.raw_total,`RawAdd.vector_result]
  mark (nu ++ `scalar_invalid) [nu ++ `scalar_action,`RawAdd.invalid_observer]
  mark (nu ++ `scalar_payload) [nu ++ `scalar_action,`RawAdd.second_signal,`RawAdd.scalar_site]
  mark (nu ++ `vector_payload) [`RawAdd.vector_site,`RawAdd.second_signal,`RawAdd.lower_two_units]
  mark (nu ++ `strict_return) [nu ++ `scalar_path,`RawAdd.preserves,`OriginalClosure.NormalAddMachine.strict_return]
  mark (flag ++ `waveform) [flag ++ `transport,flag ++ `after_set,flag ++ `status_update,`FreshFP.Strict.completeTrace,
                            `OriginalClosure.RawAddWorkloads.scalar_keep,`RawAdd.preserves]
  mark (flag ++ `first_roundoff) [flag ++ `transport,`FreshFP.Strict.checkedDecode,`RawAdd.preserves]
  mark (fft ++ `two_lane) [`OriginalClosure.RawAddWorkloads.vector]
  mark (fft ++ `scalar_body_result) [fft ++ `raw_result,`RawAdd.raw_total]
  mark (fft ++ `scalar_polynomial) [fft ++ `process_preserves,fft ++ `preserves,`RawAdd.fft_preserve,
                                    `SemanticFP.Process.firstWrite,`SemanticFP.FFTError.processResult]
  mark (fft ++ `vector_polynomial) [fft ++ `vector_preserves,fft ++ `preserves,`RawAdd.fft_preserve,
                                    `SemanticFP.FFT.vectorBody,`SemanticFP.FFTError.vectorResult]
  let read := `OriginalClosure.FirstReadback
  mark (read ++ `nu_first) [read ++ `realizes,read ++ `reflects,`RawAdd.preserves,`SemanticFP.Nu.firstReturn]
  mark (read ++ `nu_enclosure) [read ++ `reflects,`RawAdd.preserves,`SemanticFP.Nu.return_error]
  mark (read ++ `fft_first) [read ++ `realizes,read ++ `reflects,fft ++ `process_preserves]
  mark (read ++ `fft_readback) [read ++ `reflects,fft ++ `process_preserves,`SemanticFP.FFTError.processResult]
end OriginalClosure.RawAddWorkloads
