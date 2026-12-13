/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace368 : Trace s368 [w368] s369 :=
  replay_sound (as := [.instructions 13, .divisorEdges 27, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 59, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 213, .instructions 15]) (by decide +kernel)

theorem trace369 : Trace s369 [w369] s370 :=
  replay_sound (as := [.instructions 22, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 214, .instructions 15]) (by decide +kernel)

theorem trace370 : Trace s370 [w370] s371 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 215, .instructions 15]) (by decide +kernel)

theorem trace371 : Trace s371 [w371] s372 :=
  replay_sound (as := [.instructions 22, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 215, .instructions 15]) (by decide +kernel)

theorem trace372 : Trace s372 [w372] s373 :=
  replay_sound (as := [.instructions 13, .divisorEdges 45, .instructions 18, .divisorEdges 81, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 216, .instructions 15]) (by decide +kernel)

theorem trace373 : Trace s373 [w373] s374 :=
  replay_sound (as := [.instructions 22, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 217, .instructions 15]) (by decide +kernel)

theorem trace374 : Trace s374 [w374] s375 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 125, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 218, .instructions 15]) (by decide +kernel)

theorem trace375 : Trace s375 [w375] s376 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 219, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
