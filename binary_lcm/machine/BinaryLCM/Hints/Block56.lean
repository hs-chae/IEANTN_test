/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace448 : Trace s448 [w448] s449 :=
  replay_sound (as := [.instructions 22, .divisorEdges 29, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 292, .instructions 15]) (by decide +kernel)

theorem trace449 : Trace s449 [w449] s450 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 293, .instructions 15]) (by decide +kernel)

theorem trace450 : Trace s450 [w450] s451 :=
  replay_sound (as := [.instructions 22, .divisorEdges 27, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 161, .instructions 18, .divisorEdges 107, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 294, .instructions 15]) (by decide +kernel)

theorem trace451 : Trace s451 [w451] s452 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 296, .instructions 15]) (by decide +kernel)

theorem trace452 : Trace s452 [w452] s453 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 297, .instructions 15]) (by decide +kernel)

theorem trace453 : Trace s453 [w453] s454 :=
  replay_sound (as := [.instructions 13, .divisorEdges 135, .instructions 18, .divisorEdges 298, .instructions 13]) (by decide +kernel)

end BinaryLCM.Hints
