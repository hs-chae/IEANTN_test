/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace24 : Trace s24 [w24] s25 :=
  replay_sound (as := [.instructions 13, .divisorEdges 60, .instructions 15]) (by decide +kernel)

theorem trace25 : Trace s25 [w25] s26 :=
  replay_sound (as := [.instructions 13, .divisorEdges 9, .instructions 18, .divisorEdges 60, .instructions 15]) (by decide +kernel)

theorem trace26 : Trace s26 [w26] s27 :=
  replay_sound (as := [.instructions 22, .divisorEdges 60, .instructions 15]) (by decide +kernel)

theorem trace27 : Trace s27 [w27] s28 :=
  replay_sound (as := [.instructions 22, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 60, .instructions 15]) (by decide +kernel)

theorem trace28 : Trace s28 [w28] s29 :=
  replay_sound (as := [.instructions 22, .divisorEdges 15, .instructions 18, .divisorEdges 35, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 60, .instructions 15]) (by decide +kernel)

theorem trace29 : Trace s29 [w29] s30 :=
  replay_sound (as := [.instructions 22, .divisorEdges 39, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 60, .instructions 15]) (by decide +kernel)

theorem trace30 : Trace s30 [w30] s31 :=
  replay_sound (as := [.instructions 22, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 61, .instructions 15]) (by decide +kernel)

theorem trace31 : Trace s31 [w31] s32 :=
  replay_sound (as := [.instructions 22, .divisorEdges 61, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
