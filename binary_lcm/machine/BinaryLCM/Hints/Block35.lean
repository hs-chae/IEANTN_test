/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace280 : Trace s280 [w280] s281 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 151, .instructions 15]) (by decide +kernel)

theorem trace281 : Trace s281 [w281] s282 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 152, .instructions 15]) (by decide +kernel)

theorem trace282 : Trace s282 [w282] s283 :=
  replay_sound (as := [.instructions 13, .divisorEdges 152, .instructions 15]) (by decide +kernel)

theorem trace283 : Trace s283 [w283] s284 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 99, .instructions 18, .divisorEdges 153, .instructions 15]) (by decide +kernel)

theorem trace284 : Trace s284 [w284] s285 :=
  replay_sound (as := [.instructions 22, .divisorEdges 153, .instructions 15]) (by decide +kernel)

theorem trace285 : Trace s285 [w285] s286 :=
  replay_sound (as := [.instructions 13, .divisorEdges 135, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 154, .instructions 15]) (by decide +kernel)

theorem trace286 : Trace s286 [w286] s287 :=
  replay_sound (as := [.instructions 13, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 155, .instructions 15]) (by decide +kernel)

theorem trace287 : Trace s287 [w287] s288 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 35, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 155, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
