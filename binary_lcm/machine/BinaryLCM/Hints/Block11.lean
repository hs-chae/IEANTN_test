/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace88 : Trace s88 [w88] s89 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 74, .instructions 15]) (by decide +kernel)

theorem trace89 : Trace s89 [w89] s90 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 74, .instructions 15]) (by decide +kernel)

theorem trace90 : Trace s90 [w90] s91 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 74, .instructions 15]) (by decide +kernel)

theorem trace91 : Trace s91 [w91] s92 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 75, .instructions 15]) (by decide +kernel)

theorem trace92 : Trace s92 [w92] s93 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 75, .instructions 15]) (by decide +kernel)

theorem trace93 : Trace s93 [w93] s94 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 75, .instructions 15]) (by decide +kernel)

theorem trace94 : Trace s94 [w94] s95 :=
  replay_sound (as := [.instructions 13, .divisorEdges 71, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 75, .instructions 15]) (by decide +kernel)

theorem trace95 : Trace s95 [w95] s96 :=
  replay_sound (as := [.instructions 13, .divisorEdges 76, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
