/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace360 : Trace s360 [w360] s361 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 206, .instructions 15]) (by decide +kernel)

theorem trace361 : Trace s361 [w361] s362 :=
  replay_sound (as := [.instructions 13, .divisorEdges 207, .instructions 15]) (by decide +kernel)

theorem trace362 : Trace s362 [w362] s363 :=
  replay_sound (as := [.instructions 22, .divisorEdges 71, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 208, .instructions 15]) (by decide +kernel)

theorem trace363 : Trace s363 [w363] s364 :=
  replay_sound (as := [.instructions 13, .divisorEdges 209, .instructions 15]) (by decide +kernel)

theorem trace364 : Trace s364 [w364] s365 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 210, .instructions 15]) (by decide +kernel)

theorem trace365 : Trace s365 [w365] s366 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 210, .instructions 15]) (by decide +kernel)

theorem trace366 : Trace s366 [w366] s367 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 211, .instructions 15]) (by decide +kernel)

theorem trace367 : Trace s367 [w367] s368 :=
  replay_sound (as := [.instructions 22, .divisorEdges 212, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
