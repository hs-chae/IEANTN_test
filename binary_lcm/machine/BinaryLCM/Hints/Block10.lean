/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace80 : Trace s80 [w80] s81 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 72, .instructions 15]) (by decide +kernel)

theorem trace81 : Trace s81 [w81] s82 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 72, .instructions 15]) (by decide +kernel)

theorem trace82 : Trace s82 [w82] s83 :=
  replay_sound (as := [.instructions 13, .divisorEdges 39, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 69, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 72, .instructions 15]) (by decide +kernel)

theorem trace83 : Trace s83 [w83] s84 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 72, .instructions 15]) (by decide +kernel)

theorem trace84 : Trace s84 [w84] s85 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 73, .instructions 15]) (by decide +kernel)

theorem trace85 : Trace s85 [w85] s86 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 73, .instructions 15]) (by decide +kernel)

theorem trace86 : Trace s86 [w86] s87 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 73, .instructions 15]) (by decide +kernel)

theorem trace87 : Trace s87 [w87] s88 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 74, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
