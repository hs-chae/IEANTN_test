/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace224 : Trace s224 [w224] s225 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 122, .instructions 15]) (by decide +kernel)

theorem trace225 : Trace s225 [w225] s226 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 122, .instructions 15]) (by decide +kernel)

theorem trace226 : Trace s226 [w226] s227 :=
  replay_sound (as := [.instructions 13, .divisorEdges 123, .instructions 15]) (by decide +kernel)

theorem trace227 : Trace s227 [w227] s228 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 123, .instructions 15]) (by decide +kernel)

theorem trace228 : Trace s228 [w228] s229 :=
  replay_sound (as := [.instructions 13, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 124, .instructions 15]) (by decide +kernel)

theorem trace229 : Trace s229 [w229] s230 :=
  replay_sound (as := [.instructions 22, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 59, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 124, .instructions 15]) (by decide +kernel)

theorem trace230 : Trace s230 [w230] s231 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 105, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 65, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 125, .instructions 15]) (by decide +kernel)

theorem trace231 : Trace s231 [w231] s232 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 125, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
