/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace336 : Trace s336 [w336] s337 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 188, .instructions 15]) (by decide +kernel)

theorem trace337 : Trace s337 [w337] s338 :=
  replay_sound (as := [.instructions 22, .divisorEdges 11, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 171, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 189, .instructions 15]) (by decide +kernel)

theorem trace338 : Trace s338 [w338] s339 :=
  replay_sound (as := [.instructions 22, .divisorEdges 189, .instructions 15]) (by decide +kernel)

theorem trace339 : Trace s339 [w339] s340 :=
  replay_sound (as := [.instructions 13, .divisorEdges 9, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 129, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 99, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 190, .instructions 15]) (by decide +kernel)

theorem trace340 : Trace s340 [w340] s341 :=
  replay_sound (as := [.instructions 13, .divisorEdges 191, .instructions 15]) (by decide +kernel)

theorem trace341 : Trace s341 [w341] s342 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 192, .instructions 15]) (by decide +kernel)

theorem trace342 : Trace s342 [w342] s343 :=
  replay_sound (as := [.instructions 22, .divisorEdges 135, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 81, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 165, .instructions 18, .divisorEdges 192, .instructions 15]) (by decide +kernel)

theorem trace343 : Trace s343 [w343] s344 :=
  replay_sound (as := [.instructions 22, .divisorEdges 17, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 193, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
