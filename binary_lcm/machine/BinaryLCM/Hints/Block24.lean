/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace192 : Trace s192 [w192] s193 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 108, .instructions 15]) (by decide +kernel)

theorem trace193 : Trace s193 [w193] s194 :=
  replay_sound (as := [.instructions 22, .divisorEdges 108, .instructions 15]) (by decide +kernel)

theorem trace194 : Trace s194 [w194] s195 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 109, .instructions 15]) (by decide +kernel)

theorem trace195 : Trace s195 [w195] s196 :=
  replay_sound (as := [.instructions 13, .divisorEdges 15, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 109, .instructions 15]) (by decide +kernel)

theorem trace196 : Trace s196 [w196] s197 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 109, .instructions 15]) (by decide +kernel)

theorem trace197 : Trace s197 [w197] s198 :=
  replay_sound (as := [.instructions 13, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 110, .instructions 15]) (by decide +kernel)

theorem trace198 : Trace s198 [w198] s199 :=
  replay_sound (as := [.instructions 13, .divisorEdges 110, .instructions 15]) (by decide +kernel)

theorem trace199 : Trace s199 [w199] s200 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 111, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
