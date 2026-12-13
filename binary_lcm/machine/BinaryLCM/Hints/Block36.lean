/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace288 : Trace s288 [w288] s289 :=
  replay_sound (as := [.instructions 22, .divisorEdges 156, .instructions 15]) (by decide +kernel)

theorem trace289 : Trace s289 [w289] s290 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 129, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 125, .instructions 18, .divisorEdges 35, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 156, .instructions 15]) (by decide +kernel)

theorem trace290 : Trace s290 [w290] s291 :=
  replay_sound (as := [.instructions 13, .divisorEdges 157, .instructions 15]) (by decide +kernel)

theorem trace291 : Trace s291 [w291] s292 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 65, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 158, .instructions 15]) (by decide +kernel)

theorem trace292 : Trace s292 [w292] s293 :=
  replay_sound (as := [.instructions 22, .divisorEdges 9, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 101, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 158, .instructions 15]) (by decide +kernel)

theorem trace293 : Trace s293 [w293] s294 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 159, .instructions 15]) (by decide +kernel)

theorem trace294 : Trace s294 [w294] s295 :=
  replay_sound (as := [.instructions 13, .divisorEdges 160, .instructions 15]) (by decide +kernel)

theorem trace295 : Trace s295 [w295] s296 :=
  replay_sound (as := [.instructions 13, .divisorEdges 101, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 45, .instructions 18, .divisorEdges 160, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
