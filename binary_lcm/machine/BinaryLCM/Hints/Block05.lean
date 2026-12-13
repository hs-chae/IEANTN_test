/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace40 : Trace s40 [w40] s41 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 63, .instructions 15]) (by decide +kernel)

theorem trace41 : Trace s41 [w41] s42 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 63, .instructions 15]) (by decide +kernel)

theorem trace42 : Trace s42 [w42] s43 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 63, .instructions 15]) (by decide +kernel)

theorem trace43 : Trace s43 [w43] s44 :=
  replay_sound (as := [.instructions 13, .divisorEdges 59, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 63, .instructions 15]) (by decide +kernel)

theorem trace44 : Trace s44 [w44] s45 :=
  replay_sound (as := [.instructions 13, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 64, .instructions 15]) (by decide +kernel)

theorem trace45 : Trace s45 [w45] s46 :=
  replay_sound (as := [.instructions 13, .divisorEdges 64, .instructions 15]) (by decide +kernel)

theorem trace46 : Trace s46 [w46] s47 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 64, .instructions 15]) (by decide +kernel)

theorem trace47 : Trace s47 [w47] s48 :=
  replay_sound (as := [.instructions 22, .divisorEdges 64, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
