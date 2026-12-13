/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace344 : Trace s344 [w344] s345 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 137, .instructions 18, .divisorEdges 194, .instructions 15]) (by decide +kernel)

theorem trace345 : Trace s345 [w345] s346 :=
  replay_sound (as := [.instructions 13, .divisorEdges 195, .instructions 18, .divisorEdges 149, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 194, .instructions 15]) (by decide +kernel)

theorem trace346 : Trace s346 [w346] s347 :=
  replay_sound (as := [.instructions 13, .divisorEdges 195, .instructions 15]) (by decide +kernel)

theorem trace347 : Trace s347 [w347] s348 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 77, .instructions 18, .divisorEdges 196, .instructions 15]) (by decide +kernel)

theorem trace348 : Trace s348 [w348] s349 :=
  replay_sound (as := [.instructions 22, .divisorEdges 197, .instructions 15]) (by decide +kernel)

theorem trace349 : Trace s349 [w349] s350 :=
  replay_sound (as := [.instructions 22, .divisorEdges 27, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 198, .instructions 15]) (by decide +kernel)

theorem trace350 : Trace s350 [w350] s351 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 198, .instructions 15]) (by decide +kernel)

theorem trace351 : Trace s351 [w351] s352 :=
  replay_sound (as := [.instructions 13, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 87, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 65, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 71, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 107, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 95, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 199, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
