/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace56 : Trace s56 [w56] s57 :=
  replay_sound (as := [.instructions 22, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 66, .instructions 15]) (by decide +kernel)

theorem trace57 : Trace s57 [w57] s58 :=
  replay_sound (as := [.instructions 22, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 66, .instructions 15]) (by decide +kernel)

theorem trace58 : Trace s58 [w58] s59 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 67, .instructions 15]) (by decide +kernel)

theorem trace59 : Trace s59 [w59] s60 :=
  replay_sound (as := [.instructions 13, .divisorEdges 67, .instructions 15]) (by decide +kernel)

theorem trace60 : Trace s60 [w60] s61 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 67, .instructions 15]) (by decide +kernel)

theorem trace61 : Trace s61 [w61] s62 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 65, .instructions 18, .divisorEdges 67, .instructions 15]) (by decide +kernel)

theorem trace62 : Trace s62 [w62] s63 :=
  replay_sound (as := [.instructions 22, .divisorEdges 11, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 68, .instructions 15]) (by decide +kernel)

theorem trace63 : Trace s63 [w63] s64 :=
  replay_sound (as := [.instructions 22, .divisorEdges 68, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
