/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace0 : Trace s0 [w0] s1 :=
  replay_sound (as := [.instructions 21, .divisorEdges 55, .instructions 15]) (by decide +kernel)

theorem trace1 : Trace s1 [w1] s2 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 55, .instructions 15]) (by decide +kernel)

theorem trace2 : Trace s2 [w2] s3 :=
  replay_sound (as := [.instructions 13, .divisorEdges 15, .instructions 18, .divisorEdges 55, .instructions 15]) (by decide +kernel)

theorem trace3 : Trace s3 [w3] s4 :=
  replay_sound (as := [.instructions 13, .divisorEdges 56, .instructions 15]) (by decide +kernel)

theorem trace4 : Trace s4 [w4] s5 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 56, .instructions 15]) (by decide +kernel)

theorem trace5 : Trace s5 [w5] s6 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 56, .instructions 15]) (by decide +kernel)

theorem trace6 : Trace s6 [w6] s7 :=
  replay_sound (as := [.instructions 22, .divisorEdges 17, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 56, .instructions 15]) (by decide +kernel)

theorem trace7 : Trace s7 [w7] s8 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 56, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
