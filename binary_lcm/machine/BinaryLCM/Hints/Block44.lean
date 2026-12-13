/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace352 : Trace s352 [w352] s353 :=
  replay_sound (as := [.instructions 22, .divisorEdges 11, .instructions 18, .divisorEdges 200, .instructions 15]) (by decide +kernel)

theorem trace353 : Trace s353 [w353] s354 :=
  replay_sound (as := [.instructions 22, .divisorEdges 17, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 201, .instructions 15]) (by decide +kernel)

theorem trace354 : Trace s354 [w354] s355 :=
  replay_sound (as := [.instructions 13, .divisorEdges 201, .instructions 15]) (by decide +kernel)

theorem trace355 : Trace s355 [w355] s356 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 202, .instructions 15]) (by decide +kernel)

theorem trace356 : Trace s356 [w356] s357 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 203, .instructions 15]) (by decide +kernel)

theorem trace357 : Trace s357 [w357] s358 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 189, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 204, .instructions 15]) (by decide +kernel)

theorem trace358 : Trace s358 [w358] s359 :=
  replay_sound (as := [.instructions 13, .divisorEdges 205, .instructions 15]) (by decide +kernel)

theorem trace359 : Trace s359 [w359] s360 :=
  replay_sound (as := [.instructions 22, .divisorEdges 206, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
