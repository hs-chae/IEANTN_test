/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace184 : Trace s184 [w184] s185 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 105, .instructions 18, .divisorEdges 104, .instructions 15]) (by decide +kernel)

theorem trace185 : Trace s185 [w185] s186 :=
  replay_sound (as := [.instructions 22, .divisorEdges 81, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 105, .instructions 15]) (by decide +kernel)

theorem trace186 : Trace s186 [w186] s187 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 105, .instructions 15]) (by decide +kernel)

theorem trace187 : Trace s187 [w187] s188 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 106, .instructions 15]) (by decide +kernel)

theorem trace188 : Trace s188 [w188] s189 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 106, .instructions 15]) (by decide +kernel)

theorem trace189 : Trace s189 [w189] s190 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 107, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 106, .instructions 15]) (by decide +kernel)

theorem trace190 : Trace s190 [w190] s191 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 107, .instructions 15]) (by decide +kernel)

theorem trace191 : Trace s191 [w191] s192 :=
  replay_sound (as := [.instructions 22, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 107, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
