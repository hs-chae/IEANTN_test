/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace320 : Trace s320 [w320] s321 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 177, .instructions 15]) (by decide +kernel)

theorem trace321 : Trace s321 [w321] s322 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 177, .instructions 15]) (by decide +kernel)

theorem trace322 : Trace s322 [w322] s323 :=
  replay_sound (as := [.instructions 13, .divisorEdges 178, .instructions 15]) (by decide +kernel)

theorem trace323 : Trace s323 [w323] s324 :=
  replay_sound (as := [.instructions 13, .divisorEdges 21, .instructions 18, .divisorEdges 35, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 51, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 179, .instructions 15]) (by decide +kernel)

theorem trace324 : Trace s324 [w324] s325 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 179, .instructions 15]) (by decide +kernel)

theorem trace325 : Trace s325 [w325] s326 :=
  replay_sound (as := [.instructions 13, .divisorEdges 180, .instructions 15]) (by decide +kernel)

theorem trace326 : Trace s326 [w326] s327 :=
  replay_sound (as := [.instructions 13, .divisorEdges 9, .instructions 18, .divisorEdges 181, .instructions 15]) (by decide +kernel)

theorem trace327 : Trace s327 [w327] s328 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 181, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
