/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace104 : Trace s104 [w104] s105 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 78, .instructions 15]) (by decide +kernel)

theorem trace105 : Trace s105 [w105] s106 :=
  replay_sound (as := [.instructions 22, .divisorEdges 9, .instructions 18, .divisorEdges 78, .instructions 15]) (by decide +kernel)

theorem trace106 : Trace s106 [w106] s107 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 79, .instructions 15]) (by decide +kernel)

theorem trace107 : Trace s107 [w107] s108 :=
  replay_sound (as := [.instructions 13, .divisorEdges 35, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 79, .instructions 15]) (by decide +kernel)

theorem trace108 : Trace s108 [w108] s109 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 79, .instructions 15]) (by decide +kernel)

theorem trace109 : Trace s109 [w109] s110 :=
  replay_sound (as := [.instructions 22, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 79, .instructions 15]) (by decide +kernel)

theorem trace110 : Trace s110 [w110] s111 :=
  replay_sound (as := [.instructions 22, .divisorEdges 80, .instructions 15]) (by decide +kernel)

theorem trace111 : Trace s111 [w111] s112 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 80, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
