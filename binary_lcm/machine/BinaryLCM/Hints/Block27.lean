/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace216 : Trace s216 [w216] s217 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 118, .instructions 15]) (by decide +kernel)

theorem trace217 : Trace s217 [w217] s218 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 118, .instructions 15]) (by decide +kernel)

theorem trace218 : Trace s218 [w218] s219 :=
  replay_sound (as := [.instructions 22, .divisorEdges 5, .instructions 18, .divisorEdges 119, .instructions 15]) (by decide +kernel)

theorem trace219 : Trace s219 [w219] s220 :=
  replay_sound (as := [.instructions 22, .divisorEdges 87, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 81, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 119, .instructions 15]) (by decide +kernel)

theorem trace220 : Trace s220 [w220] s221 :=
  replay_sound (as := [.instructions 13, .divisorEdges 120, .instructions 15]) (by decide +kernel)

theorem trace221 : Trace s221 [w221] s222 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 120, .instructions 15]) (by decide +kernel)

theorem trace222 : Trace s222 [w222] s223 :=
  replay_sound (as := [.instructions 13, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 121, .instructions 15]) (by decide +kernel)

theorem trace223 : Trace s223 [w223] s224 :=
  replay_sound (as := [.instructions 22, .divisorEdges 121, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
