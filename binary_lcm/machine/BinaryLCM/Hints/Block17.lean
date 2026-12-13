/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace136 : Trace s136 [w136] s137 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 77, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 45, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 88, .instructions 15]) (by decide +kernel)

theorem trace137 : Trace s137 [w137] s138 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 88, .instructions 15]) (by decide +kernel)

theorem trace138 : Trace s138 [w138] s139 :=
  replay_sound (as := [.instructions 22, .divisorEdges 88, .instructions 15]) (by decide +kernel)

theorem trace139 : Trace s139 [w139] s140 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 89, .instructions 15]) (by decide +kernel)

theorem trace140 : Trace s140 [w140] s141 :=
  replay_sound (as := [.instructions 13, .divisorEdges 89, .instructions 15]) (by decide +kernel)

theorem trace141 : Trace s141 [w141] s142 :=
  replay_sound (as := [.instructions 13, .divisorEdges 89, .instructions 15]) (by decide +kernel)

theorem trace142 : Trace s142 [w142] s143 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 59, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 35, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 90, .instructions 15]) (by decide +kernel)

theorem trace143 : Trace s143 [w143] s144 :=
  replay_sound (as := [.instructions 22, .divisorEdges 5, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 90, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
