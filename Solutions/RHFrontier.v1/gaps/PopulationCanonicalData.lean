/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Nodes.PopulationFourierNorm.v1.Tables
import PopulationAffineData
set_option autoImplicit false
namespace RHFrontier.Population.Canonical

theorem encoded_alias : PopulationFourierNorm.v1.Tables.encoded = Data.encoded := rfl

theorem affine_nodes_alias : PopulationFourierNorm.v1.Tables.affineNodes =
    Data.affineNodes := rfl

end RHFrontier.Population.Canonical

#print axioms RHFrontier.Population.Canonical.encoded_alias
#print axioms RHFrontier.Population.Canonical.affine_nodes_alias
