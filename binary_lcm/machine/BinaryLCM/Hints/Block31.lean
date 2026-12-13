/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace248 : Trace s248 [w248] s249 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 133, .instructions 15]) (by decide +kernel)

theorem trace249 : Trace s249 [w249] s250 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 134, .instructions 15]) (by decide +kernel)

theorem trace250 : Trace s250 [w250] s251 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 71, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 134, .instructions 15]) (by decide +kernel)

theorem trace251 : Trace s251 [w251] s252 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 135, .instructions 15]) (by decide +kernel)

theorem trace252 : Trace s252 [w252] s253 :=
  replay_sound (as := [.instructions 22, .divisorEdges 41, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 135, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 77, .instructions 18, .divisorEdges 135, .instructions 15]) (by decide +kernel)

theorem trace253 : Trace s253 [w253] s254 :=
  replay_sound (as := [.instructions 13, .divisorEdges 29, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 136, .instructions 15]) (by decide +kernel)

theorem trace254 : Trace s254 [w254] s255 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 137, .instructions 15]) (by decide +kernel)

theorem trace255 : Trace s255 [w255] s256 :=
  replay_sound (as := [.instructions 13, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 137, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
