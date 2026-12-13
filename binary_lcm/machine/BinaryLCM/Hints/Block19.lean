/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace152 : Trace s152 [w152] s153 :=
  replay_sound (as := [.instructions 13, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 93, .instructions 15]) (by decide +kernel)

theorem trace153 : Trace s153 [w153] s154 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 93, .instructions 15]) (by decide +kernel)

theorem trace154 : Trace s154 [w154] s155 :=
  replay_sound (as := [.instructions 22, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 94, .instructions 15]) (by decide +kernel)

theorem trace155 : Trace s155 [w155] s156 :=
  replay_sound (as := [.instructions 22, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 94, .instructions 15]) (by decide +kernel)

theorem trace156 : Trace s156 [w156] s157 :=
  replay_sound (as := [.instructions 13, .divisorEdges 15, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 45, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 94, .instructions 15]) (by decide +kernel)

theorem trace157 : Trace s157 [w157] s158 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 95, .instructions 15]) (by decide +kernel)

theorem trace158 : Trace s158 [w158] s159 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 95, .instructions 15]) (by decide +kernel)

theorem trace159 : Trace s159 [w159] s160 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 71, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 95, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
