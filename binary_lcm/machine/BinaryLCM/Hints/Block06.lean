/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace48 : Trace s48 [w48] s49 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 65, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 64, .instructions 15]) (by decide +kernel)

theorem trace49 : Trace s49 [w49] s50 :=
  replay_sound (as := [.instructions 22, .divisorEdges 65, .instructions 15]) (by decide +kernel)

theorem trace50 : Trace s50 [w50] s51 :=
  replay_sound (as := [.instructions 13, .divisorEdges 27, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 65, .instructions 15]) (by decide +kernel)

theorem trace51 : Trace s51 [w51] s52 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 65, .instructions 15]) (by decide +kernel)

theorem trace52 : Trace s52 [w52] s53 :=
  replay_sound (as := [.instructions 13, .divisorEdges 29, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 65, .instructions 15]) (by decide +kernel)

theorem trace53 : Trace s53 [w53] s54 :=
  replay_sound (as := [.instructions 13, .divisorEdges 66, .instructions 15]) (by decide +kernel)

theorem trace54 : Trace s54 [w54] s55 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 66, .instructions 15]) (by decide +kernel)

theorem trace55 : Trace s55 [w55] s56 :=
  replay_sound (as := [.instructions 22, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 66, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
