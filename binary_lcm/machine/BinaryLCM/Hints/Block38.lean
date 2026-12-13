/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace304 : Trace s304 [w304] s305 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 125, .instructions 18, .divisorEdges 166, .instructions 15]) (by decide +kernel)

theorem trace305 : Trace s305 [w305] s306 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 166, .instructions 15]) (by decide +kernel)

theorem trace306 : Trace s306 [w306] s307 :=
  replay_sound (as := [.instructions 13, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 167, .instructions 15]) (by decide +kernel)

theorem trace307 : Trace s307 [w307] s308 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 71, .instructions 18, .divisorEdges 168, .instructions 15]) (by decide +kernel)

theorem trace308 : Trace s308 [w308] s309 :=
  replay_sound (as := [.instructions 22, .divisorEdges 168, .instructions 15]) (by decide +kernel)

theorem trace309 : Trace s309 [w309] s310 :=
  replay_sound (as := [.instructions 22, .divisorEdges 57, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 169, .instructions 15]) (by decide +kernel)

theorem trace310 : Trace s310 [w310] s311 :=
  replay_sound (as := [.instructions 22, .divisorEdges 170, .instructions 15]) (by decide +kernel)

theorem trace311 : Trace s311 [w311] s312 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 165, .instructions 18, .divisorEdges 69, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 170, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
