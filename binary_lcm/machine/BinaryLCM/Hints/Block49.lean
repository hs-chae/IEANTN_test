/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace392 : Trace s392 [w392] s393 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 234, .instructions 15]) (by decide +kernel)

theorem trace393 : Trace s393 [w393] s394 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 235, .instructions 15]) (by decide +kernel)

theorem trace394 : Trace s394 [w394] s395 :=
  replay_sound (as := [.instructions 22, .divisorEdges 236, .instructions 15]) (by decide +kernel)

theorem trace395 : Trace s395 [w395] s396 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 237, .instructions 15]) (by decide +kernel)

theorem trace396 : Trace s396 [w396] s397 :=
  replay_sound (as := [.instructions 13, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 238, .instructions 15]) (by decide +kernel)

theorem trace397 : Trace s397 [w397] s398 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 239, .instructions 15]) (by decide +kernel)

theorem trace398 : Trace s398 [w398] s399 :=
  replay_sound (as := [.instructions 22, .divisorEdges 240, .instructions 15]) (by decide +kernel)

theorem trace399 : Trace s399 [w399] s400 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 241, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
