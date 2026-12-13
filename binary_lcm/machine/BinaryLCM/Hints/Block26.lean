/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace208 : Trace s208 [w208] s209 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 69, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 115, .instructions 15]) (by decide +kernel)

theorem trace209 : Trace s209 [w209] s210 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 35, .instructions 18, .divisorEdges 115, .instructions 15]) (by decide +kernel)

theorem trace210 : Trace s210 [w210] s211 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 115, .instructions 15]) (by decide +kernel)

theorem trace211 : Trace s211 [w211] s212 :=
  replay_sound (as := [.instructions 22, .divisorEdges 105, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 116, .instructions 15]) (by decide +kernel)

theorem trace212 : Trace s212 [w212] s213 :=
  replay_sound (as := [.instructions 13, .divisorEdges 27, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 101, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 116, .instructions 15]) (by decide +kernel)

theorem trace213 : Trace s213 [w213] s214 :=
  replay_sound (as := [.instructions 13, .divisorEdges 57, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 59, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 117, .instructions 15]) (by decide +kernel)

theorem trace214 : Trace s214 [w214] s215 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 101, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 117, .instructions 15]) (by decide +kernel)

theorem trace215 : Trace s215 [w215] s216 :=
  replay_sound (as := [.instructions 13, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 118, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
