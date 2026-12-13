/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace176 : Trace s176 [w176] s177 :=
  replay_sound (as := [.instructions 22, .divisorEdges 99, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 101, .instructions 15]) (by decide +kernel)

theorem trace177 : Trace s177 [w177] s178 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 102, .instructions 15]) (by decide +kernel)

theorem trace178 : Trace s178 [w178] s179 :=
  replay_sound (as := [.instructions 22, .divisorEdges 5, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 95, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 102, .instructions 15]) (by decide +kernel)

theorem trace179 : Trace s179 [w179] s180 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 59, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 103, .instructions 15]) (by decide +kernel)

theorem trace180 : Trace s180 [w180] s181 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 103, .instructions 15]) (by decide +kernel)

theorem trace181 : Trace s181 [w181] s182 :=
  replay_sound (as := [.instructions 13, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 103, .instructions 15]) (by decide +kernel)

theorem trace182 : Trace s182 [w182] s183 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 104, .instructions 15]) (by decide +kernel)

theorem trace183 : Trace s183 [w183] s184 :=
  replay_sound (as := [.instructions 13, .divisorEdges 104, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
