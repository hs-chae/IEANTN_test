/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace440 : Trace s440 [w440] s441 :=
  replay_sound (as := [.instructions 13, .divisorEdges 283, .instructions 15]) (by decide +kernel)

theorem trace441 : Trace s441 [w441] s442 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 284, .instructions 15]) (by decide +kernel)

theorem trace442 : Trace s442 [w442] s443 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 285, .instructions 15]) (by decide +kernel)

theorem trace443 : Trace s443 [w443] s444 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 286, .instructions 15]) (by decide +kernel)

theorem trace444 : Trace s444 [w444] s445 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 288, .instructions 15]) (by decide +kernel)

theorem trace445 : Trace s445 [w445] s446 :=
  replay_sound (as := [.instructions 13, .divisorEdges 289, .instructions 15]) (by decide +kernel)

theorem trace446 : Trace s446 [w446] s447 :=
  replay_sound (as := [.instructions 13, .divisorEdges 125, .instructions 18, .divisorEdges 290, .instructions 15]) (by decide +kernel)

theorem trace447 : Trace s447 [w447] s448 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 275, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 291, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
