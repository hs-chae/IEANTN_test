/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace384 : Trace s384 [w384] s385 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 227, .instructions 15]) (by decide +kernel)

theorem trace385 : Trace s385 [w385] s386 :=
  replay_sound (as := [.instructions 13, .divisorEdges 9, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 228, .instructions 15]) (by decide +kernel)

theorem trace386 : Trace s386 [w386] s387 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 229, .instructions 15]) (by decide +kernel)

theorem trace387 : Trace s387 [w387] s388 :=
  replay_sound (as := [.instructions 22, .divisorEdges 17, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 105, .instructions 18, .divisorEdges 229, .instructions 15]) (by decide +kernel)

theorem trace388 : Trace s388 [w388] s389 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 71, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 191, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 209, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 57, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 230, .instructions 15]) (by decide +kernel)

theorem trace389 : Trace s389 [w389] s390 :=
  replay_sound (as := [.instructions 22, .divisorEdges 5, .instructions 18, .divisorEdges 231, .instructions 15]) (by decide +kernel)

theorem trace390 : Trace s390 [w390] s391 :=
  replay_sound (as := [.instructions 22, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 232, .instructions 15]) (by decide +kernel)

theorem trace391 : Trace s391 [w391] s392 :=
  replay_sound (as := [.instructions 13, .divisorEdges 57, .instructions 18, .divisorEdges 5, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 41, .instructions 18, .divisorEdges 233, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
