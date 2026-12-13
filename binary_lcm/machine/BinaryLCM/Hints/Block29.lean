/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace232 : Trace s232 [w232] s233 :=
  replay_sound (as := [.instructions 13, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 35, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 125, .instructions 15]) (by decide +kernel)

theorem trace233 : Trace s233 [w233] s234 :=
  replay_sound (as := [.instructions 22, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 126, .instructions 15]) (by decide +kernel)

theorem trace234 : Trace s234 [w234] s235 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 126, .instructions 15]) (by decide +kernel)

theorem trace235 : Trace s235 [w235] s236 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 127, .instructions 15]) (by decide +kernel)

theorem trace236 : Trace s236 [w236] s237 :=
  replay_sound (as := [.instructions 22, .divisorEdges 127, .instructions 15]) (by decide +kernel)

theorem trace237 : Trace s237 [w237] s238 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 128, .instructions 15]) (by decide +kernel)

theorem trace238 : Trace s238 [w238] s239 :=
  replay_sound (as := [.instructions 13, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 59, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 128, .instructions 15]) (by decide +kernel)

theorem trace239 : Trace s239 [w239] s240 :=
  replay_sound (as := [.instructions 22, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 59, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 129, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
