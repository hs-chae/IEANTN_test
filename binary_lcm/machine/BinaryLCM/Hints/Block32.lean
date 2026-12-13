/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace256 : Trace s256 [w256] s257 :=
  replay_sound (as := [.instructions 22, .divisorEdges 71, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 65, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 138, .instructions 15]) (by decide +kernel)

theorem trace257 : Trace s257 [w257] s258 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 138, .instructions 15]) (by decide +kernel)

theorem trace258 : Trace s258 [w258] s259 :=
  replay_sound (as := [.instructions 13, .divisorEdges 9, .instructions 18, .divisorEdges 139, .instructions 15]) (by decide +kernel)

theorem trace259 : Trace s259 [w259] s260 :=
  replay_sound (as := [.instructions 22, .divisorEdges 15, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 139, .instructions 15]) (by decide +kernel)

theorem trace260 : Trace s260 [w260] s261 :=
  replay_sound (as := [.instructions 13, .divisorEdges 140, .instructions 15]) (by decide +kernel)

theorem trace261 : Trace s261 [w261] s262 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 140, .instructions 15]) (by decide +kernel)

theorem trace262 : Trace s262 [w262] s263 :=
  replay_sound (as := [.instructions 22, .divisorEdges 141, .instructions 15]) (by decide +kernel)

theorem trace263 : Trace s263 [w263] s264 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 137, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 141, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
