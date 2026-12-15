# Selected consumer types and axiom output

## Lcm.v1

```text
Lcm.v1.challenge_lcmUpto_not_highlyAbundant : Dusart2018.v1.proposition_5_4 → Lcm.v1.lcmUpto_not_highlyAbundant
'Lcm.v1.challenge_lcmUpto_not_highlyAbundant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Lcm.v2

```text
Lcm.v2.challenge_lcmUpto_not_highlyAbundant_of_primeGap : Lcm.v2.lcmUpto_not_highlyAbundant_of_primeGap
'Lcm.v2.challenge_lcmUpto_not_highlyAbundant_of_primeGap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## QRHPropagation.v1

```text
QRHPropagation.v1.challenge_theta_power_bound : QRHCH2.v5.psi_refined_bound → QRHPropagation.v1.theta_power_bound
'QRHPropagation.v1.challenge_theta_power_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
QRHPropagation.v1.challenge_pi_power_bound : QRHPropagation.v1.theta_power_bound → QRHPropagation.v1.pi_power_bound
'QRHPropagation.v1.challenge_pi_power_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
QRHPropagation.v1.challenge_short_prime_intervals : QRHPropagation.v1.theta_power_bound →
  PrimeInterval.v1.eTheta_criterion → QRHPropagation.v1.short_prime_intervals
'QRHPropagation.v1.challenge_short_prime_intervals' depends on axioms: [propext, Classical.choice, Quot.sound]
QRHPropagation.v1.challenge_fks2_classical_replay : QRHPropagation.v1.theta_power_bound →
  FKS2.v2.theorem_3 → QRHPropagation.v1.fks2_classical_replay
'QRHPropagation.v1.challenge_fks2_classical_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
QRHPropagation.v1.challenge_theta_density_bound : QRHCH2.v2.psi_density_frontier → QRHPropagation.v1.theta_density_bound
'QRHPropagation.v1.challenge_theta_density_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
QRHPropagation.v1.challenge_pi_density_bound : QRHPropagation.v1.theta_density_bound →
  QRHPropagation.v1.pi_density_bound
'QRHPropagation.v1.challenge_pi_density_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
QRHPropagation.v1.challenge_density_prime_intervals : QRHPropagation.v1.theta_density_bound →
  PrimeInterval.v1.eTheta_criterion → QRHPropagation.v1.density_prime_intervals
'QRHPropagation.v1.challenge_density_prime_intervals' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## QRHPropagation.v2

```text
QRHPropagation.v2.challenge_theta_frontier : QRHCH2.v2.psi_density_frontier → QRHPropagation.v2.theta_frontier
'QRHPropagation.v2.challenge_theta_frontier' depends on axioms: [propext, Classical.choice, Quot.sound]
QRHPropagation.v2.challenge_pi_density_300 : QRHCH2.v2.psi_density_frontier → QRHPropagation.v2.pi_density_300
'QRHPropagation.v2.challenge_pi_density_300' depends on axioms: [propext, Classical.choice, Quot.sound]
QRHPropagation.v2.challenge_prime_intervals_192 : QRHCH2.v2.psi_density_frontier →
  PrimeInterval.v1.eTheta_criterion → QRHPropagation.v2.prime_intervals_192
'QRHPropagation.v2.challenge_prime_intervals_192' depends on axioms: [propext, Classical.choice, Quot.sound]
QRHPropagation.v2.challenge_prime_intervals_300 : QRHCH2.v2.psi_density_frontier →
  PrimeInterval.v1.eTheta_criterion → QRHPropagation.v2.prime_intervals_300
'QRHPropagation.v2.challenge_prime_intervals_300' depends on axioms: [propext, Classical.choice, Quot.sound]
QRHPropagation.v2.challenge_classical_three : QRHCH2.v2.psi_density_frontier → QRHPropagation.v2.classical_three
'QRHPropagation.v2.challenge_classical_three' depends on axioms: [propext, Classical.choice, Quot.sound]
QRHPropagation.v2.challenge_mu_300 : QRHCH2.v2.psi_density_frontier → QRHPropagation.v2.mu_300
'QRHPropagation.v2.challenge_mu_300' depends on axioms: [propext, Classical.choice, Quot.sound]
CH2.v10.challenge_polynomial_transfer : CH2.v2.proposition_2_4_upper →
  CH2.v2.proposition_2_4_lower →
    ZeroCount.v1.rvm_error_bound →
      ZeroCount.v1.rvm_error_small →
        ZetaHadamard.v1.logDeriv_partial_fractions →
          ZetaLogDeriv.v1.logDeriv_functional_equation →
            ZetaLogDerivValues.v1.logDeriv_two →
              ZetaLogDerivValues.v1.logDeriv_three_halves →
                ZetaLogDerivValues.v1.logDeriv_neg_one →
                  ZetaLogDerivValues.v1.logDeriv_laurent_alternating →
                    GammaAsymptotics.v2.digamma_sub_log_isBigO_strip →
                      CotangentSeries.v1.cot_series_zeta_values →
                        LowZeroes.v1.no_zeroes_below_first_ordinate → CH2.v10.polynomial_transfer
'CH2.v10.challenge_polynomial_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
QRHCH2.v6.challenge_psi_polynomial_bound : CH2.v10.polynomial_transfer →
  OpenAIQRH.v1.zeta_seven_eighths → QRHCH2.v6.psi_polynomial_bound
'QRHCH2.v6.challenge_psi_polynomial_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
DudekPlattNumerics.v6.challenge_pi_two_sided_144 : QRHCH2.v2.psi_density_frontier →
  DudekPlattNumerics.v6.pi_two_sided_144
'DudekPlattNumerics.v6.challenge_pi_two_sided_144' depends on axioms: [propext, Classical.choice, Quot.sound]
BKLNW.v4.challenge_table8_phase2 : QRHCH2.v2.psi_density_frontier → BKLNW.v4.table8_phase2
'BKLNW.v4.challenge_table8_phase2' depends on axioms: [propext, Classical.choice, Quot.sound]
PlattTrudgian2021.v2.challenge_numerical_profile : QRHCH2.v2.psi_density_frontier →
  PlattTrudgian2021.v2.numerical_profile
'PlattTrudgian2021.v2.challenge_numerical_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
Lcm.v3.challenge_log_growth : QRHCH2.v2.psi_density_frontier → Lcm.v3.log_growth
'Lcm.v3.challenge_log_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
Primorial.v1.challenge_log_growth : QRHCH2.v2.psi_density_frontier → Primorial.v1.log_growth
'Primorial.v1.challenge_log_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
FKS2.v3.challenge_psi_hybrid : QRHPropagation.v2.classical_three → FKS.v2.psi_classical_bound → FKS2.v3.psi_hybrid
'FKS2.v3.challenge_psi_hybrid' depends on axioms: [propext, Classical.choice, Quot.sound]
FKS2.v3.challenge_theta_hybrid : QRHPropagation.v2.classical_three → FKS2.v1.corollary_14 → FKS2.v3.theta_hybrid
'FKS2.v3.challenge_theta_hybrid' depends on axioms: [propext, Classical.choice, Quot.sound]
FKS2.v3.challenge_pi_hybrid_22 : QRHPropagation.v2.classical_three → FKS2.v1.corollary_22 → FKS2.v3.pi_hybrid_22
'FKS2.v3.challenge_pi_hybrid_22' depends on axioms: [propext, Classical.choice, Quot.sound]
FKS2.v3.challenge_pi_hybrid_23 : QRHPropagation.v2.classical_three → FKS2.v1.corollary_23 → FKS2.v3.pi_hybrid_23
'FKS2.v3.challenge_pi_hybrid_23' depends on axioms: [propext, Classical.choice, Quot.sound]
FKS2.v3.challenge_pi_fks2_rounded : QRHCH2.v2.psi_density_frontier → FKS2.v2.theorem_3 → FKS2.v3.pi_fks2_rounded
'FKS2.v3.challenge_pi_fks2_rounded' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## DudekPlattNumerics.v5

```text
DudekPlattNumerics.v5.challenge_pi_two_sided_qrh : QRHCH2.v5.psi_refined_bound → DudekPlattNumerics.v5.pi_two_sided_qrh
'DudekPlattNumerics.v5.challenge_pi_two_sided_qrh' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## DudekPlattNumerics.v6

```text
DudekPlattNumerics.v6.challenge_pi_two_sided_144 : QRHCH2.v2.psi_density_frontier →
  DudekPlattNumerics.v6.pi_two_sided_144
'DudekPlattNumerics.v6.challenge_pi_two_sided_144' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Table4Evolution.v1

```text
Table4Evolution.AgentASource.Kernel.decode_k : PVCore.decode Table4Evolution.AgentASource.program =
  some
    (Table4Evolution.AgentASource.xsQ, 1 / 2 ^ 73,
      [(PVCore.Sign.plus, Table4Evolution.AgentASource.anchorQ),
        (PVCore.Sign.plus, Table4Evolution.AgentASource.pointQ),
        (PVCore.Sign.plus, Table4Evolution.AgentASource.tailQ)])
'Table4Evolution.AgentASource.Kernel.decode_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.AgentASource.Kernel.upper_k : PVCore.upperFrom Table4Evolution.AgentASource.source
    Table4Evolution.AgentASource.program (1 / 10 ^ 30) (12228 / 10 ^ 24) Table4Evolution.AgentASource.xsQ (1 / 2 ^ 73)
    [(PVCore.Sign.plus, Table4Evolution.AgentASource.anchorQ), (PVCore.Sign.plus, Table4Evolution.AgentASource.pointQ),
      (PVCore.Sign.plus, Table4Evolution.AgentASource.tailQ)] =
  true
'Table4Evolution.AgentASource.Kernel.upper_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.AgentASource.Kernel.cells_k : Table4Evolution.cellsOK (1 / 8) 73
    (fun x => Table4Evolution.AgentASource.K) Table4Evolution.AgentASource.bs Table4Evolution.AgentASource.xsQ =
  true
'Table4Evolution.AgentASource.Kernel.cells_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.AgentASource.Kernel.const_k : Table4Evolution.constOK (1 / 8) Table4Evolution.AgentASource.K
    Table4Evolution.AgentASource.K Table4Evolution.AgentASource.anchorQ Table4Evolution.AgentASource.pointQ
    Table4Evolution.AgentASource.tailQ =
  true
'Table4Evolution.AgentASource.Kernel.const_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.AgentASource.Kernel.certificate_k : PVCore.upperCheck Table4Evolution.AgentASource.source
    Table4Evolution.AgentASource.program (1 / 10 ^ 30) (12228 / 10 ^ 24) =
  true
'Table4Evolution.AgentASource.Kernel.certificate_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.AgentASource.Kernel.pi_from_theta_power_source : IEANTN.HasPowerLogBound IEANTN.Eθ
    (9904e-6 + 1 / 10 ^ 12) 0 (7 / 8) (Real.exp 300) →
  FKS2.v6.table4_anchor_300 → IEANTN.HasNumericalBound IEANTN.Eπ (12228 / 10 ^ 24) (Real.exp 330)
'Table4Evolution.AgentASource.Kernel.pi_from_theta_power_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Table4Evolution.AgentATrunc.Kernel.decode_k : PVCore.decode Table4Evolution.AgentATrunc.program =
  some
    (Table4Evolution.AgentATrunc.xsQ, 1 / 2 ^ 73,
      [(PVCore.Sign.plus, Table4Evolution.AgentATrunc.anchorQ), (PVCore.Sign.plus, Table4Evolution.AgentATrunc.pointQ),
        (PVCore.Sign.plus, Table4Evolution.AgentATrunc.tailQ)])
'Table4Evolution.AgentATrunc.Kernel.decode_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.AgentATrunc.Kernel.upper_k : PVCore.upperFrom Table4Evolution.AgentATrunc.source
    Table4Evolution.AgentATrunc.program (1 / 10 ^ 30) (12078 / 10 ^ 24) Table4Evolution.AgentATrunc.xsQ (1 / 2 ^ 73)
    [(PVCore.Sign.plus, Table4Evolution.AgentATrunc.anchorQ), (PVCore.Sign.plus, Table4Evolution.AgentATrunc.pointQ),
      (PVCore.Sign.plus, Table4Evolution.AgentATrunc.tailQ)] =
  true
'Table4Evolution.AgentATrunc.Kernel.upper_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.AgentATrunc.Kernel.cells_k : Table4Evolution.cellsOK (1 / 8) 73 (fun x => Table4Evolution.AgentATrunc.K)
    Table4Evolution.AgentATrunc.bs Table4Evolution.AgentATrunc.xsQ =
  true
'Table4Evolution.AgentATrunc.Kernel.cells_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.AgentATrunc.Kernel.const_k : Table4Evolution.constOK (1 / 8) Table4Evolution.AgentATrunc.K
    Table4Evolution.AgentATrunc.K Table4Evolution.AgentATrunc.anchorQ Table4Evolution.AgentATrunc.pointQ
    Table4Evolution.AgentATrunc.tailQ =
  true
'Table4Evolution.AgentATrunc.Kernel.const_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.AgentATrunc.Kernel.certificate_k : PVCore.upperCheck Table4Evolution.AgentATrunc.source
    Table4Evolution.AgentATrunc.program (1 / 10 ^ 30) (12078 / 10 ^ 24) =
  true
'Table4Evolution.AgentATrunc.Kernel.certificate_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.AgentATrunc.Kernel.pi_from_theta_power : IEANTN.HasPowerLogBound IEANTN.Eθ (9782e-6 + 1 / 10 ^ 12) 0
    (7 / 8) (Real.exp 300) →
  FKS2.v6.table4_anchor_300 → IEANTN.HasNumericalBound IEANTN.Eπ (12078 / 10 ^ 24) (Real.exp 330)
'Table4Evolution.AgentATrunc.Kernel.pi_from_theta_power' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.QRHTrunc.Kernel.decode_k : PVCore.decode Table4Evolution.QRHTrunc.program =
  some
    (Table4Evolution.QRHTrunc.xsQ, 1 / 2 ^ 55,
      [(PVCore.Sign.plus, Table4Evolution.QRHTrunc.anchorQ), (PVCore.Sign.plus, Table4Evolution.QRHTrunc.pointQ),
        (PVCore.Sign.plus, Table4Evolution.QRHTrunc.tailQ)])
'Table4Evolution.QRHTrunc.Kernel.decode_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.QRHTrunc.Kernel.upper_k : PVCore.upperFrom Table4Evolution.QRHTrunc.source
    Table4Evolution.QRHTrunc.program (1 / 10 ^ 30) (5 / 10 ^ 16) Table4Evolution.QRHTrunc.xsQ (1 / 2 ^ 55)
    [(PVCore.Sign.plus, Table4Evolution.QRHTrunc.anchorQ), (PVCore.Sign.plus, Table4Evolution.QRHTrunc.pointQ),
      (PVCore.Sign.plus, Table4Evolution.QRHTrunc.tailQ)] =
  true
'Table4Evolution.QRHTrunc.Kernel.upper_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.QRHTrunc.Kernel.cells_k : Table4Evolution.cellsOK (1 / 8) 55 Table4Evolution.qrhM
    Table4Evolution.QRHTrunc.bs Table4Evolution.QRHTrunc.xsQ =
  true
'Table4Evolution.QRHTrunc.Kernel.cells_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.QRHTrunc.Kernel.const_k : Table4Evolution.constOK (1 / 8) (Table4Evolution.qrhM 300)
    (Table4Evolution.qrhM 330) Table4Evolution.QRHTrunc.anchorQ Table4Evolution.QRHTrunc.pointQ
    Table4Evolution.QRHTrunc.tailQ =
  true
'Table4Evolution.QRHTrunc.Kernel.const_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.QRHTrunc.Kernel.certificate_k : PVCore.upperCheck Table4Evolution.QRHTrunc.source
    Table4Evolution.QRHTrunc.program (1 / 10 ^ 30) (5 / 10 ^ 16) =
  true
'Table4Evolution.QRHTrunc.Kernel.certificate_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.QRHTrunc.Kernel.qrh_pi : QRHCH2.v5.psi_refined_bound →
  FKS2.v6.table4_anchor_300 → FKS2Numerics.v7.qrh_pi
'Table4Evolution.QRHTrunc.Kernel.qrh_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.OldTrunc.Kernel.decode_k : PVCore.decode Table4Evolution.OldTrunc.program =
  some
    (Table4Evolution.OldTrunc.xsQ, 1 / 2 ^ 48,
      [(PVCore.Sign.plus, Table4Evolution.OldTrunc.anchorQ), (PVCore.Sign.plus, Table4Evolution.OldTrunc.pointQ),
        (PVCore.Sign.plus, Table4Evolution.OldTrunc.tailQ)])
'Table4Evolution.OldTrunc.Kernel.decode_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.OldTrunc.Kernel.upper_k : PVCore.upperFrom Table4Evolution.OldTrunc.source
    Table4Evolution.OldTrunc.program (4 / 10 ^ 27) (169 / 10 ^ 14) Table4Evolution.OldTrunc.xsQ (1 / 2 ^ 48)
    [(PVCore.Sign.plus, Table4Evolution.OldTrunc.anchorQ), (PVCore.Sign.plus, Table4Evolution.OldTrunc.pointQ),
      (PVCore.Sign.plus, Table4Evolution.OldTrunc.tailQ)] =
  true
'Table4Evolution.OldTrunc.Kernel.upper_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.OldTrunc.Kernel.cells_k : Table4Evolution.cellsOK 0 48 Table4Evolution.stepM Table4Evolution.OldTrunc.bs
    Table4Evolution.OldTrunc.xsQ =
  true
'Table4Evolution.OldTrunc.Kernel.cells_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.OldTrunc.Kernel.const_k : Table4Evolution.constOK 0 (Table4Evolution.stepM 300)
    (Table4Evolution.stepM 330) Table4Evolution.OldTrunc.anchorQ Table4Evolution.OldTrunc.pointQ
    Table4Evolution.OldTrunc.tailQ =
  true
'Table4Evolution.OldTrunc.Kernel.const_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.OldTrunc.Kernel.certificate_k : PVCore.upperCheck Table4Evolution.OldTrunc.source
    Table4Evolution.OldTrunc.program (4 / 10 ^ 27) (169 / 10 ^ 14) =
  true
'Table4Evolution.OldTrunc.Kernel.certificate_k' depends on axioms: [propext, Classical.choice, Quot.sound]
Table4Evolution.OldTrunc.Kernel.old_pi : FKS2.v8.table3_theta_300 →
  FKS2.v8.table3_theta_310 →
    FKS2.v8.table3_theta_320 → FKS2.v8.table3_theta_330 → FKS2.v6.table4_anchor_300 → FKS2Numerics.v6.old_pi
'Table4Evolution.OldTrunc.Kernel.old_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
```
