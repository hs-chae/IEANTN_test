/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace240 : Trace s240 [w240] s241 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 129, .instructions 15]) (by decide +kernel)

theorem trace241 : Trace s241 [w241] s242 :=
  replay_sound (as := [.instructions 22, .divisorEdges 45, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 130, .instructions 15]) (by decide +kernel)

theorem trace242 : Trace s242 [w242] s243 :=
  replay_sound (as := [.instructions 13, .divisorEdges 130, .instructions 15]) (by decide +kernel)

theorem trace243 : Trace s243 [w243] s244 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 131, .instructions 15]) (by decide +kernel)

theorem trace244 : Trace s244 [w244] s245 :=
  replay_sound (as := [.instructions 13, .divisorEdges 77, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 131, .instructions 15]) (by decide +kernel)

theorem trace245 : Trace s245 [w245] s246 :=
  replay_sound (as := [.instructions 22, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 132, .instructions 15]) (by decide +kernel)

theorem trace246 : Trace s246 [w246] s247 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 107, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 132, .instructions 15]) (by decide +kernel)

theorem trace247 : Trace s247 [w247] s248 :=
  replay_sound (as := [.instructions 22, .divisorEdges 11, .instructions 18, .divisorEdges 133, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
