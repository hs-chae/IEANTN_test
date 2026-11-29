/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import A04SafeCanonical

namespace RHFrontier.A04.Canonical

theorem actual_theta
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds) :
    FiniteThetaSafe.v1.bounds :=
  FiniteThetaSafe.v1.challenge_bounds hPsi hTable

theorem actual_full_family
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds)
    (hg : GreenSmooth.v1.formula) (hn : Nicolas.v1.spectral_bound)
    (hb : BPTOffOrdinate.v1.bound) (hRH : RH.v1.hypothesis) :
    PrimePopulationFrontier.v4.full_family_1e10 :=
  PrimePopulationFrontier.v4.challenge_full_family_1e10 (actual_theta hPsi hTable)
    (RHFrontier.A04.PopulationRepair.actual_octic_tail hg hn hb hRH)

theorem actual_density_one
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds)
    (hg : GreenSmooth.v1.formula) (hn : Nicolas.v1.spectral_bound)
    (hb : BPTOffOrdinate.v1.bound) (hRH : RH.v1.hypothesis) :
    PrimePopulationFrontier.v4.density_one_1e10 :=
  PrimePopulationFrontier.v4.challenge_density_one_1e10 (actual_theta hPsi hTable)
    (RHFrontier.A04.PopulationRepair.actual_octic_tail hg hn hb hRH)

theorem actual_shifted_sqrt
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds)
    (hg : GreenSmooth.v1.formula) (hn : Nicolas.v1.spectral_bound)
    (hb : BPTOffOrdinate.v1.bound) (hRH : RH.v1.hypothesis) :
    PrimePopulationFrontier.v4.shifted_sqrt_1e10 :=
  PrimePopulationFrontier.v4.challenge_shifted_sqrt_1e10 (actual_theta hPsi hTable)
    (RHFrontier.A04.PopulationRepair.actual_octic_tail hg hn hb hRH)

end RHFrontier.A04.Canonical
