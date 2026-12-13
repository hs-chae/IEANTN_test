/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace112 : Trace s112 [w112] s113 :=
  replay_sound (as := [.instructions 13, .divisorEdges 80, .instructions 15]) (by decide +kernel)

theorem trace113 : Trace s113 [w113] s114 :=
  replay_sound (as := [.instructions 13, .divisorEdges 81, .instructions 15]) (by decide +kernel)

theorem trace114 : Trace s114 [w114] s115 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 81, .instructions 15]) (by decide +kernel)

theorem trace115 : Trace s115 [w115] s116 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 81, .instructions 15]) (by decide +kernel)

theorem trace116 : Trace s116 [w116] s117 :=
  replay_sound (as := [.instructions 13, .divisorEdges 82, .instructions 15]) (by decide +kernel)

theorem trace117 : Trace s117 [w117] s118 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 82, .instructions 15]) (by decide +kernel)

theorem trace118 : Trace s118 [w118] s119 :=
  replay_sound (as := [.instructions 13, .divisorEdges 82, .instructions 15]) (by decide +kernel)

theorem trace119 : Trace s119 [w119] s120 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 83, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
