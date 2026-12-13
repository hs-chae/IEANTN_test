/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace120 : Trace s120 [w120] s121 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 83, .instructions 15]) (by decide +kernel)

theorem trace121 : Trace s121 [w121] s122 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 83, .instructions 15]) (by decide +kernel)

theorem trace122 : Trace s122 [w122] s123 :=
  replay_sound (as := [.instructions 13, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 81, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 45, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 71, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 83, .instructions 15]) (by decide +kernel)

theorem trace123 : Trace s123 [w123] s124 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 84, .instructions 15]) (by decide +kernel)

theorem trace124 : Trace s124 [w124] s125 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 84, .instructions 15]) (by decide +kernel)

theorem trace125 : Trace s125 [w125] s126 :=
  replay_sound (as := [.instructions 22, .divisorEdges 84, .instructions 15]) (by decide +kernel)

theorem trace126 : Trace s126 [w126] s127 :=
  replay_sound (as := [.instructions 13, .divisorEdges 85, .instructions 15]) (by decide +kernel)

theorem trace127 : Trace s127 [w127] s128 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 85, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
