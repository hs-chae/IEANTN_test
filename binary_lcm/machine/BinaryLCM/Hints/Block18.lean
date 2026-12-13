/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace144 : Trace s144 [w144] s145 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 90, .instructions 15]) (by decide +kernel)

theorem trace145 : Trace s145 [w145] s146 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 90, .instructions 15]) (by decide +kernel)

theorem trace146 : Trace s146 [w146] s147 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 91, .instructions 15]) (by decide +kernel)

theorem trace147 : Trace s147 [w147] s148 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 91, .instructions 15]) (by decide +kernel)

theorem trace148 : Trace s148 [w148] s149 :=
  replay_sound (as := [.instructions 13, .divisorEdges 92, .instructions 15]) (by decide +kernel)

theorem trace149 : Trace s149 [w149] s150 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 35, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 92, .instructions 15]) (by decide +kernel)

theorem trace150 : Trace s150 [w150] s151 :=
  replay_sound (as := [.instructions 22, .divisorEdges 92, .instructions 15]) (by decide +kernel)

theorem trace151 : Trace s151 [w151] s152 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 93, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
