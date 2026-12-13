/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace96 : Trace s96 [w96] s97 :=
  replay_sound (as := [.instructions 13, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 76, .instructions 15]) (by decide +kernel)

theorem trace97 : Trace s97 [w97] s98 :=
  replay_sound (as := [.instructions 22, .divisorEdges 39, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 35, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 76, .instructions 15]) (by decide +kernel)

theorem trace98 : Trace s98 [w98] s99 :=
  replay_sound (as := [.instructions 22, .divisorEdges 76, .instructions 15]) (by decide +kernel)

theorem trace99 : Trace s99 [w99] s100 :=
  replay_sound (as := [.instructions 22, .divisorEdges 77, .instructions 15]) (by decide +kernel)

theorem trace100 : Trace s100 [w100] s101 :=
  replay_sound (as := [.instructions 13, .divisorEdges 69, .instructions 18, .divisorEdges 77, .instructions 15]) (by decide +kernel)

theorem trace101 : Trace s101 [w101] s102 :=
  replay_sound (as := [.instructions 13, .divisorEdges 77, .instructions 15]) (by decide +kernel)

theorem trace102 : Trace s102 [w102] s103 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 17, .instructions 18, .divisorEdges 35, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 77, .instructions 15]) (by decide +kernel)

theorem trace103 : Trace s103 [w103] s104 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 45, .instructions 18, .divisorEdges 39, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 78, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
