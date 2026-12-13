/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace400 : Trace s400 [w400] s401 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 242, .instructions 15]) (by decide +kernel)

theorem trace401 : Trace s401 [w401] s402 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 95, .instructions 18, .divisorEdges 243, .instructions 15]) (by decide +kernel)

theorem trace402 : Trace s402 [w402] s403 :=
  replay_sound (as := [.instructions 13, .divisorEdges 244, .instructions 15]) (by decide +kernel)

theorem trace403 : Trace s403 [w403] s404 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 51, .instructions 18, .divisorEdges 244, .instructions 15]) (by decide +kernel)

theorem trace404 : Trace s404 [w404] s405 :=
  replay_sound (as := [.instructions 13, .divisorEdges 15, .instructions 18, .divisorEdges 245, .instructions 15]) (by decide +kernel)

theorem trace405 : Trace s405 [w405] s406 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 27, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 29, .instructions 18, .divisorEdges 246, .instructions 15]) (by decide +kernel)

theorem trace406 : Trace s406 [w406] s407 :=
  replay_sound (as := [.instructions 22, .divisorEdges 5, .instructions 18, .divisorEdges 247, .instructions 15]) (by decide +kernel)

theorem trace407 : Trace s407 [w407] s408 :=
  replay_sound (as := [.instructions 22, .divisorEdges 155, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 111, .instructions 18, .divisorEdges 248, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
