/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace128 : Trace s128 [w128] s129 :=
  replay_sound (as := [.instructions 13, .divisorEdges 85, .instructions 15]) (by decide +kernel)

theorem trace129 : Trace s129 [w129] s130 :=
  replay_sound (as := [.instructions 22, .divisorEdges 85, .instructions 15]) (by decide +kernel)

theorem trace130 : Trace s130 [w130] s131 :=
  replay_sound (as := [.instructions 22, .divisorEdges 27, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 86, .instructions 15]) (by decide +kernel)

theorem trace131 : Trace s131 [w131] s132 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 86, .instructions 15]) (by decide +kernel)

theorem trace132 : Trace s132 [w132] s133 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 86, .instructions 15]) (by decide +kernel)

theorem trace133 : Trace s133 [w133] s134 :=
  replay_sound (as := [.instructions 22, .divisorEdges 11, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 87, .instructions 15]) (by decide +kernel)

theorem trace134 : Trace s134 [w134] s135 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 69, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 87, .instructions 15]) (by decide +kernel)

theorem trace135 : Trace s135 [w135] s136 :=
  replay_sound (as := [.instructions 13, .divisorEdges 87, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
