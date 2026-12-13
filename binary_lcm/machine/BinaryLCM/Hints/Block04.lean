/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace32 : Trace s32 [w32] s33 :=
  replay_sound (as := [.instructions 13, .divisorEdges 61, .instructions 15]) (by decide +kernel)

theorem trace33 : Trace s33 [w33] s34 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 61, .instructions 15]) (by decide +kernel)

theorem trace34 : Trace s34 [w34] s35 :=
  replay_sound (as := [.instructions 13, .divisorEdges 62, .instructions 15]) (by decide +kernel)

theorem trace35 : Trace s35 [w35] s36 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 62, .instructions 15]) (by decide +kernel)

theorem trace36 : Trace s36 [w36] s37 :=
  replay_sound (as := [.instructions 22, .divisorEdges 41, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 62, .instructions 15]) (by decide +kernel)

theorem trace37 : Trace s37 [w37] s38 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 51, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 45, .instructions 18, .divisorEdges 35, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 62, .instructions 15]) (by decide +kernel)

theorem trace38 : Trace s38 [w38] s39 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 62, .instructions 15]) (by decide +kernel)

theorem trace39 : Trace s39 [w39] s40 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 63, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
