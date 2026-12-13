/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace296 : Trace s296 [w296] s297 :=
  replay_sound (as := [.instructions 22, .divisorEdges 161, .instructions 15]) (by decide +kernel)

theorem trace297 : Trace s297 [w297] s298 :=
  replay_sound (as := [.instructions 22, .divisorEdges 161, .instructions 15]) (by decide +kernel)

theorem trace298 : Trace s298 [w298] s299 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 162, .instructions 15]) (by decide +kernel)

theorem trace299 : Trace s299 [w299] s300 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 163, .instructions 15]) (by decide +kernel)

theorem trace300 : Trace s300 [w300] s301 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 163, .instructions 15]) (by decide +kernel)

theorem trace301 : Trace s301 [w301] s302 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 51, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 101, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 164, .instructions 15]) (by decide +kernel)

theorem trace302 : Trace s302 [w302] s303 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 165, .instructions 15]) (by decide +kernel)

theorem trace303 : Trace s303 [w303] s304 :=
  replay_sound (as := [.instructions 22, .divisorEdges 105, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 165, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
