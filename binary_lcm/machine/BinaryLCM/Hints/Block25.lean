/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace200 : Trace s200 [w200] s201 :=
  replay_sound (as := [.instructions 13, .divisorEdges 111, .instructions 15]) (by decide +kernel)

theorem trace201 : Trace s201 [w201] s202 :=
  replay_sound (as := [.instructions 22, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 112, .instructions 15]) (by decide +kernel)

theorem trace202 : Trace s202 [w202] s203 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 112, .instructions 15]) (by decide +kernel)

theorem trace203 : Trace s203 [w203] s204 :=
  replay_sound (as := [.instructions 13, .divisorEdges 71, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 45, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 65, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 77, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 112, .instructions 15]) (by decide +kernel)

theorem trace204 : Trace s204 [w204] s205 :=
  replay_sound (as := [.instructions 22, .divisorEdges 113, .instructions 15]) (by decide +kernel)

theorem trace205 : Trace s205 [w205] s206 :=
  replay_sound (as := [.instructions 13, .divisorEdges 113, .instructions 15]) (by decide +kernel)

theorem trace206 : Trace s206 [w206] s207 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 114, .instructions 15]) (by decide +kernel)

theorem trace207 : Trace s207 [w207] s208 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 59, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 114, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
