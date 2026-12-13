/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace64 : Trace s64 [w64] s65 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 68, .instructions 15]) (by decide +kernel)

theorem trace65 : Trace s65 [w65] s66 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 45, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 68, .instructions 15]) (by decide +kernel)

theorem trace66 : Trace s66 [w66] s67 :=
  replay_sound (as := [.instructions 13, .divisorEdges 59, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 69, .instructions 15]) (by decide +kernel)

theorem trace67 : Trace s67 [w67] s68 :=
  replay_sound (as := [.instructions 13, .divisorEdges 69, .instructions 15]) (by decide +kernel)

theorem trace68 : Trace s68 [w68] s69 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 45, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 69, .instructions 15]) (by decide +kernel)

theorem trace69 : Trace s69 [w69] s70 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 69, .instructions 15]) (by decide +kernel)

theorem trace70 : Trace s70 [w70] s71 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 70, .instructions 15]) (by decide +kernel)

theorem trace71 : Trace s71 [w71] s72 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 70, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
