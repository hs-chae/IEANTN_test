/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace328 : Trace s328 [w328] s329 :=
  replay_sound (as := [.instructions 13, .divisorEdges 11, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 101, .instructions 18, .divisorEdges 71, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 87, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 171, .instructions 18, .divisorEdges 51, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 182, .instructions 15]) (by decide +kernel)

theorem trace329 : Trace s329 [w329] s330 :=
  replay_sound (as := [.instructions 13, .divisorEdges 11, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 183, .instructions 15]) (by decide +kernel)

theorem trace330 : Trace s330 [w330] s331 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 183, .instructions 15]) (by decide +kernel)

theorem trace331 : Trace s331 [w331] s332 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 69, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 184, .instructions 15]) (by decide +kernel)

theorem trace332 : Trace s332 [w332] s333 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 185, .instructions 15]) (by decide +kernel)

theorem trace333 : Trace s333 [w333] s334 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 186, .instructions 15]) (by decide +kernel)

theorem trace334 : Trace s334 [w334] s335 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 186, .instructions 15]) (by decide +kernel)

theorem trace335 : Trace s335 [w335] s336 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 155, .instructions 18, .divisorEdges 187, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
