/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace272 : Trace s272 [w272] s273 :=
  replay_sound (as := [.instructions 13, .divisorEdges 146, .instructions 15]) (by decide +kernel)

theorem trace273 : Trace s273 [w273] s274 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 77, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 147, .instructions 15]) (by decide +kernel)

theorem trace274 : Trace s274 [w274] s275 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 99, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 45, .instructions 18, .divisorEdges 148, .instructions 15]) (by decide +kernel)

theorem trace275 : Trace s275 [w275] s276 :=
  replay_sound (as := [.instructions 13, .divisorEdges 148, .instructions 15]) (by decide +kernel)

theorem trace276 : Trace s276 [w276] s277 :=
  replay_sound (as := [.instructions 22, .divisorEdges 149, .instructions 15]) (by decide +kernel)

theorem trace277 : Trace s277 [w277] s278 :=
  replay_sound (as := [.instructions 13, .divisorEdges 149, .instructions 15]) (by decide +kernel)

theorem trace278 : Trace s278 [w278] s279 :=
  replay_sound (as := [.instructions 13, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 150, .instructions 15]) (by decide +kernel)

theorem trace279 : Trace s279 [w279] s280 :=
  replay_sound (as := [.instructions 22, .divisorEdges 39, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 87, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 150, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
