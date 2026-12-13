/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace264 : Trace s264 [w264] s265 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 142, .instructions 15]) (by decide +kernel)

theorem trace265 : Trace s265 [w265] s266 :=
  replay_sound (as := [.instructions 13, .divisorEdges 142, .instructions 15]) (by decide +kernel)

theorem trace266 : Trace s266 [w266] s267 :=
  replay_sound (as := [.instructions 13, .divisorEdges 143, .instructions 15]) (by decide +kernel)

theorem trace267 : Trace s267 [w267] s268 :=
  replay_sound (as := [.instructions 22, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 129, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 35, .instructions 18, .divisorEdges 144, .instructions 15]) (by decide +kernel)

theorem trace268 : Trace s268 [w268] s269 :=
  replay_sound (as := [.instructions 13, .divisorEdges 144, .instructions 15]) (by decide +kernel)

theorem trace269 : Trace s269 [w269] s270 :=
  replay_sound (as := [.instructions 13, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 145, .instructions 15]) (by decide +kernel)

theorem trace270 : Trace s270 [w270] s271 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 145, .instructions 15]) (by decide +kernel)

theorem trace271 : Trace s271 [w271] s272 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 95, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 146, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
