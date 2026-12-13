/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace416 : Trace s416 [w416] s417 :=
  replay_sound (as := [.instructions 22, .divisorEdges 257, .instructions 15]) (by decide +kernel)

theorem trace417 : Trace s417 [w417] s418 :=
  replay_sound (as := [.instructions 13, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 258, .instructions 15]) (by decide +kernel)

theorem trace418 : Trace s418 [w418] s419 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 259, .instructions 15]) (by decide +kernel)

theorem trace419 : Trace s419 [w419] s420 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 260, .instructions 15]) (by decide +kernel)

theorem trace420 : Trace s420 [w420] s421 :=
  replay_sound (as := [.instructions 22, .divisorEdges 57, .instructions 18, .divisorEdges 261, .instructions 15]) (by decide +kernel)

theorem trace421 : Trace s421 [w421] s422 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 263, .instructions 15]) (by decide +kernel)

theorem trace422 : Trace s422 [w422] s423 :=
  replay_sound (as := [.instructions 22, .divisorEdges 27, .instructions 18, .divisorEdges 69, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 264, .instructions 15]) (by decide +kernel)

theorem trace423 : Trace s423 [w423] s424 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 265, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
