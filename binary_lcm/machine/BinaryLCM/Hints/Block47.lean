/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace376 : Trace s376 [w376] s377 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 45, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 220, .instructions 15]) (by decide +kernel)

theorem trace377 : Trace s377 [w377] s378 :=
  replay_sound (as := [.instructions 22, .divisorEdges 221, .instructions 15]) (by decide +kernel)

theorem trace378 : Trace s378 [w378] s379 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 222, .instructions 15]) (by decide +kernel)

theorem trace379 : Trace s379 [w379] s380 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 101, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 59, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 222, .instructions 15]) (by decide +kernel)

theorem trace380 : Trace s380 [w380] s381 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 223, .instructions 15]) (by decide +kernel)

theorem trace381 : Trace s381 [w381] s382 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 87, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 224, .instructions 15]) (by decide +kernel)

theorem trace382 : Trace s382 [w382] s383 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 71, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 225, .instructions 15]) (by decide +kernel)

theorem trace383 : Trace s383 [w383] s384 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 226, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
