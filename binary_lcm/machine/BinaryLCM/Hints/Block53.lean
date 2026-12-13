/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace424 : Trace s424 [w424] s425 :=
  replay_sound (as := [.instructions 13, .divisorEdges 266, .instructions 15]) (by decide +kernel)

theorem trace425 : Trace s425 [w425] s426 :=
  replay_sound (as := [.instructions 22, .divisorEdges 69, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 171, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 267, .instructions 15]) (by decide +kernel)

theorem trace426 : Trace s426 [w426] s427 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 268, .instructions 15]) (by decide +kernel)

theorem trace427 : Trace s427 [w427] s428 :=
  replay_sound (as := [.instructions 13, .divisorEdges 15, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 81, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 269, .instructions 15]) (by decide +kernel)

theorem trace428 : Trace s428 [w428] s429 :=
  replay_sound (as := [.instructions 13, .divisorEdges 270, .instructions 15]) (by decide +kernel)

theorem trace429 : Trace s429 [w429] s430 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 271, .instructions 15]) (by decide +kernel)

theorem trace430 : Trace s430 [w430] s431 :=
  replay_sound (as := [.instructions 13, .divisorEdges 272, .instructions 15]) (by decide +kernel)

theorem trace431 : Trace s431 [w431] s432 :=
  replay_sound (as := [.instructions 22, .divisorEdges 273, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
