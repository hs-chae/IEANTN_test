/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace72 : Trace s72 [w72] s73 :=
  replay_sound (as := [.instructions 22, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 70, .instructions 15]) (by decide +kernel)

theorem trace73 : Trace s73 [w73] s74 :=
  replay_sound (as := [.instructions 13, .divisorEdges 70, .instructions 15]) (by decide +kernel)

theorem trace74 : Trace s74 [w74] s75 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 71, .instructions 15]) (by decide +kernel)

theorem trace75 : Trace s75 [w75] s76 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 51, .instructions 18, .divisorEdges 71, .instructions 15]) (by decide +kernel)

theorem trace76 : Trace s76 [w76] s77 :=
  replay_sound (as := [.instructions 13, .divisorEdges 71, .instructions 15]) (by decide +kernel)

theorem trace77 : Trace s77 [w77] s78 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 71, .instructions 15]) (by decide +kernel)

theorem trace78 : Trace s78 [w78] s79 :=
  replay_sound (as := [.instructions 22, .divisorEdges 11, .instructions 18, .divisorEdges 71, .instructions 15]) (by decide +kernel)

theorem trace79 : Trace s79 [w79] s80 :=
  replay_sound (as := [.instructions 22, .divisorEdges 35, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 72, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
