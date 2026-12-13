/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace8 : Trace s8 [w8] s9 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 56, .instructions 15]) (by decide +kernel)

theorem trace9 : Trace s9 [w9] s10 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 57, .instructions 15]) (by decide +kernel)

theorem trace10 : Trace s10 [w10] s11 :=
  replay_sound (as := [.instructions 22, .divisorEdges 57, .instructions 15]) (by decide +kernel)

theorem trace11 : Trace s11 [w11] s12 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 57, .instructions 15]) (by decide +kernel)

theorem trace12 : Trace s12 [w12] s13 :=
  replay_sound (as := [.instructions 13, .divisorEdges 41, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 57, .instructions 15]) (by decide +kernel)

theorem trace13 : Trace s13 [w13] s14 :=
  replay_sound (as := [.instructions 13, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 57, .instructions 15]) (by decide +kernel)

theorem trace14 : Trace s14 [w14] s15 :=
  replay_sound (as := [.instructions 13, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 58, .instructions 15]) (by decide +kernel)

theorem trace15 : Trace s15 [w15] s16 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 58, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
