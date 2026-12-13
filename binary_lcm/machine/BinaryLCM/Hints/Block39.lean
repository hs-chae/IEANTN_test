/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace312 : Trace s312 [w312] s313 :=
  replay_sound (as := [.instructions 22, .divisorEdges 171, .instructions 15]) (by decide +kernel)

theorem trace313 : Trace s313 [w313] s314 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 125, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 172, .instructions 15]) (by decide +kernel)

theorem trace314 : Trace s314 [w314] s315 :=
  replay_sound (as := [.instructions 13, .divisorEdges 11, .instructions 18, .divisorEdges 71, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 51, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 172, .instructions 15]) (by decide +kernel)

theorem trace315 : Trace s315 [w315] s316 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 173, .instructions 15]) (by decide +kernel)

theorem trace316 : Trace s316 [w316] s317 :=
  replay_sound (as := [.instructions 13, .divisorEdges 174, .instructions 15]) (by decide +kernel)

theorem trace317 : Trace s317 [w317] s318 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 129, .instructions 18, .divisorEdges 174, .instructions 15]) (by decide +kernel)

theorem trace318 : Trace s318 [w318] s319 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 137, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 175, .instructions 15]) (by decide +kernel)

theorem trace319 : Trace s319 [w319] s320 :=
  replay_sound (as := [.instructions 13, .divisorEdges 176, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
