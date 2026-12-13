/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import ASL.Arithmetic
import ASL.ReaderInputs

namespace BinaryLCM.ASL.IntegerReader

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem uint_source : Source Inputs.uint .uint uintProgram := by decide +kernel
theorem sint_source : Source Inputs.sint .sint sintProgram := by decide +kernel

theorem official_uint (x : BitVec (Width k)) (v : Int) :
    Evaluates Inputs.uint .uint x v ↔ v = (x.toNat : Int) := uint_iff uint_source x v

theorem official_sint (x : BitVec (Width k)) (v : Int) :
    Evaluates Inputs.sint .sint x v ↔ v = x.toInt := sint_iff sint_source x v

#print axioms official_uint
#print axioms official_sint
end BinaryLCM.ASL.IntegerReader
