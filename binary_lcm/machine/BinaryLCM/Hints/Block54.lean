/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace432 : Trace s432 [w432] s433 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 274, .instructions 15]) (by decide +kernel)

theorem trace433 : Trace s433 [w433] s434 :=
  replay_sound (as := [.instructions 13, .divisorEdges 275, .instructions 15]) (by decide +kernel)

theorem trace434 : Trace s434 [w434] s435 :=
  replay_sound (as := [.instructions 22, .divisorEdges 27, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 276, .instructions 15]) (by decide +kernel)

theorem trace435 : Trace s435 [w435] s436 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 87, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 278, .instructions 15]) (by decide +kernel)

theorem trace436 : Trace s436 [w436] s437 :=
  replay_sound (as := [.instructions 22, .divisorEdges 11, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 197, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 195, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 279, .instructions 15]) (by decide +kernel)

theorem trace437 : Trace s437 [w437] s438 :=
  replay_sound (as := [.instructions 22, .divisorEdges 101, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 280, .instructions 15]) (by decide +kernel)

theorem trace438 : Trace s438 [w438] s439 :=
  replay_sound (as := [.instructions 13, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 281, .instructions 15]) (by decide +kernel)

theorem trace439 : Trace s439 [w439] s440 :=
  replay_sound (as := [.instructions 22, .divisorEdges 29, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 191, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 282, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
