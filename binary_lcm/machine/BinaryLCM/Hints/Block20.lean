/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import BinaryLCM.Hints.States

namespace BinaryLCM.Hints

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem trace160 : Trace s160 [w160] s161 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 96, .instructions 15]) (by decide +kernel)

theorem trace161 : Trace s161 [w161] s162 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 96, .instructions 15]) (by decide +kernel)

theorem trace162 : Trace s162 [w162] s163 :=
  replay_sound (as := [.instructions 22, .divisorEdges 27, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 96, .instructions 15]) (by decide +kernel)

theorem trace163 : Trace s163 [w163] s164 :=
  replay_sound (as := [.instructions 13, .divisorEdges 41, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 97, .instructions 15]) (by decide +kernel)

theorem trace164 : Trace s164 [w164] s165 :=
  replay_sound (as := [.instructions 13, .divisorEdges 45, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 21, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 97, .instructions 15]) (by decide +kernel)

theorem trace165 : Trace s165 [w165] s166 :=
  replay_sound (as := [.instructions 22, .divisorEdges 3, .instructions 18, .divisorEdges 65, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 15, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 97, .instructions 15]) (by decide +kernel)

theorem trace166 : Trace s166 [w166] s167 :=
  replay_sound (as := [.instructions 22, .divisorEdges 17, .instructions 18, .divisorEdges 11, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 9, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 98, .instructions 15]) (by decide +kernel)

theorem trace167 : Trace s167 [w167] s168 :=
  replay_sound (as := [.instructions 13, .divisorEdges 1, .instructions 18, .divisorEdges 65, .instructions 18, .divisorEdges 3, .instructions 18, .divisorEdges 1, .instructions 18, .divisorEdges 98, .instructions 15]) (by decide +kernel)

end BinaryLCM.Hints
