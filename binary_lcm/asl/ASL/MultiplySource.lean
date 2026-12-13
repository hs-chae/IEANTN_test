/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import ASL.PlatformQuote
import ASL.ReaderInputs

namespace BinaryLCM.ASL.Multiply
open Offside

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

def wideCode : Code := asl_checked_code% (program Inputs.umulh)
def accumCode : Code := asl_checked_code% (program Inputs.madd)
def divideCode : Code := asl_checked_code% (program Inputs.udiv)

theorem wide_source : program Inputs.umulh = some wideCode := by decide +kernel
theorem madd_source : program Inputs.madd = some accumCode := by decide +kernel
theorem msub_source : program Inputs.msub = some accumCode := by decide +kernel
theorem divide_source : program Inputs.udiv = some divideCode := by decide +kernel

def sourceText : String → Option String
  | "umulh.xml" => some Inputs.umulh | "madd.xml" => some Inputs.madd
  | "msub.xml" => some Inputs.msub | "udiv.xml" => some Inputs.udiv | _ => none

def cached : String → Option Code
  | "umulh.xml" => some wideCode | "madd.xml" | "msub.xml" => some accumCode
  | "udiv.xml" => some divideCode | _ => none

theorem cached_correct (f : String) : (sourceText f).bind program = cached f := by
  unfold sourceText cached
  split <;> simp_all [wide_source, madd_source, msub_source, divide_source]

end BinaryLCM.ASL.Multiply
