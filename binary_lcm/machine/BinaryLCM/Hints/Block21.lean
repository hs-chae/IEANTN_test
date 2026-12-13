/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace168 : Trace s168 [w168] s169 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 59, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 98, .instructions 15]) (by decide +kernel)

theorem trace169 : Trace s169 [w169] s170 :=
  replay_sound (as := [.instructions 22, .divisorEdges 29, .instructions 18, .divisorEdges 99, .instructions 15]) (by decide +kernel)

theorem trace170 : Trace s170 [w170] s171 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 99, .instructions 15]) (by decide +kernel)

theorem trace171 : Trace s171 [w171] s172 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 99, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 99, .instructions 15]) (by decide +kernel)

theorem trace172 : Trace s172 [w172] s173 :=
  replay_sound (as := [.instructions 22, .divisorEdges 45, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 100, .instructions 15]) (by decide +kernel)

theorem trace173 : Trace s173 [w173] s174 :=
  replay_sound (as := [.instructions 22, .divisorEdges 100, .instructions 15]) (by decide +kernel)

theorem trace174 : Trace s174 [w174] s175 :=
  replay_sound (as := [.instructions 13, .divisorEdges 27, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 101, .instructions 15]) (by decide +kernel)

theorem trace175 : Trace s175 [w175] s176 :=
  replay_sound (as := [.instructions 22, .divisorEdges 101, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
