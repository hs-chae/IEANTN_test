# Quantitative PNT frontier: source-linked reading table

Frozen25-card mathematical comparison view; source links corrected to the actual published repositories. Unknown comparisons remain unknown. Original v2 JSON/reading table are preserved.

## finite-psi

|ψ(x)−x| ≤ 0.8033√x; published comparator: −0.8 ≤ (x−ψ(x))/√x ≤ 0.81.

**Domain:** New: every real101≤x≤12000. Published Eq.6.2: every real100≤x≤5·10¹⁰.

**Premises:** New finite result has no analytic/RH input; actual C→AST→execution→correctness→real-cell consumer. Published comparator retains its original literature-backed computation.

**Comparison:** 0.8033<0.81. The new x−ψ upper bound is stronger by0.0067√x. The published lower x−ψ bound−0.8 is stronger than−0.8033, so retain the signed intersection [−0.8,0.8033]. No global best-known claim.

**Verdict:** strict_improvement_of_the_two_sided_constant_on_the_common_domain

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/pv/psi-source-cold-v2/run/RESULT.json', '/data/ivy-rh-frontier-20261128/pnt/PSI_SOURCE_COLD_INDEPENDENT_EVIDENCE_v1.json']

[Lean FinitePsiSource.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FinitePsiSource/v1/Conclusions.lean#L15) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FinitePsiSource/v1/formalization.yaml)

[Lean ButheNumerics.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ButheNumerics/v1/Conclusions.lean#L79) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ButheNumerics/v1/formalization.yaml)

[Primary: Büthe Eq.(6.2), printed2004/PDF14](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=14)

## finite-theta-upper

θ(x)−x ≤ 0.8033√x. Existing published signed bound: θ(x)−x < −0.05√x.

**Domain:** New101≤x≤12000; strict published bound1≤x≤10¹⁹. The published bound dominates throughout the entire new101..12000 domain.

**Premises:** New uses ψ and θ≤ψ; comparator is Büthe Eq.(1.7), distinct from the refuted Eq.(1.6).

**Comparison:** −0.05√x < +0.8033√x for positive x. This is a valid downstream consumer, not a new θ-upper frontier.

**Verdict:** dominated_on_overlap

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/network/IEANTN/Nodes/FinitePsiSource/v1/Conclusions.lean']

[Lean FinitePsiSource.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FinitePsiSource/v1/Conclusions.lean#L15) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FinitePsiSource/v1/formalization.yaml)

[Lean Buthe.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe/v1/Conclusions.lean#L32) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe/v1/formalization.yaml)

[Primary: Büthe Theorem2 Eq.(1.7), printed1992/PDF2](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=2)

## buthe-real-theta-refuted

Published and installed: x−θ(x) ≤ 1.95√x. Kernel counter: 1.95√(2853/2) < 2853/2−θ(2853/2).

**Domain:** Claimed1423≤x≤10¹⁹; counterx=1426.5 lies inside. θ(x)=Σp≤x logp, so there is no prime-endpoint ambiguity.

**Premises:** The refutation uses no analytic or numerical source premise; finite prime/log inequalities are kernel checked. The published source is faithfully transcribed.

**Comparison:** This false all-real input cannot be used as evidence for an RH consequence. It does not by itself refute the population/count conclusions. We repair those derivations from a weaker integer source fragment plus a proved interpolation allowance.

**Verdict:** refuted_source_statement_not_a_Lean_transcription_mismatch

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/network/Solutions/RHFrontier.v1/pnt/ButheRealThetaCounter.lean', '/data/ivy-rh-frontier-20261128/pnt/theta-counter-build-v1/RESULT.json', '/data/ivy-rh-frontier-20261128/pnt/source-audit/BUTHE_REAL_THETA_CONFIRMED_FINDING_v1.json']

[Lean Buthe.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe/v1/Conclusions.lean#L39) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe/v1/formalization.yaml)

[Primary: Büthe Theorem2 Eq.(1.6) and definition Eq.(1.4), printed1992/PDF2](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=2)

## integer-population-repair

Integer input n−θ(n)≤1.95√n ⇒ real y−θ(y)≤1.95√y+1. Count: ((8c/9)−0.91015+4.2/logx)√x < #{p prime:x<p<x+c√xlogx}.

**Domain:** Integer premise1423≤n≤10¹⁹. Count c∈[1.03,16],x≥e¹⁰; entire smaller family c∈[1.03,3],x≥1423. Shifted density-one window width2.14891875√xlogx−4.725√x contains>√x primes for every x≥1423.

**Premises:** Retains the weaker integer restriction of the printed source as an explicit unproved literature premise, the separate true signed lower source input0.05√x<x−θ(x), and the unchanged original RH tail/provider assumptions. The real interpolation+1 is formally proved, not silently dropped.

**Comparison:** The old v1 false real premise is superseded. The new conditional theorem is stronger as an implication because its premise is weaker. It does not prove the integer literature input or establish an optimal population coefficient.

**Verdict:** same_conclusions_from_a_weaker_input_with_an_explicit_unit_allowance

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/network/Solutions/RHFrontier.v1/pnt/IntegerThetaPopulation.lean', '/data/ivy-rh-frontier-20261128/integration/population-slack-build-v1/RESULT.json']

[Lean ButheIntegerInput.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ButheIntegerInput/v1/Conclusions.lean#L15) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ButheIntegerInput/v1/formalization.yaml)

[Lean PrimePopulationFrontier.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimePopulationFrontier/v1/Conclusions.lean#L14) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimePopulationFrontier/v1/formalization.yaml)

[Lean PrimePopulationFrontier.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimePopulationFrontier/v2/Conclusions.lean#L14) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimePopulationFrontier/v2/formalization.yaml)

[Lean RHPrimeIndexFrontier.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeIndexFrontier/v1/Conclusions.lean#L14) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeIndexFrontier/v1/formalization.yaml)

[Lean RHPrimeIndexFrontier.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeIndexFrontier/v2/Conclusions.lean#L14) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeIndexFrontier/v2/formalization.yaml)

[Primary: Weaker integer restriction of Eq.(1.6), and separate Eq.(1.7); real+1 interpolation is an original proved bridge](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=2)

## buthe-full-psi

|x−ψ(x)|≤0.94√x; Eq.6.2 sharper signed envelope−0.8√x≤x−ψ(x)≤0.81√x.

**Domain:** Full0.94:11<x≤10¹⁹. Sharper signed Eq.6.2 only100≤x≤5·10¹⁰. Table1 has its own row intervals, retained separately.

**Premises:** Published computational source claims, not new source-first proofs of the entire stated range.

**Comparison:** Never propagate0.81 to arbitrary child or main arguments above5·10¹⁰. Retain0.94 outside the sharper range and the exact Table1 rows where available. New finite0.8033 is a local additional branch.

**Verdict:** retain_piecewise_signed_portfolio_not_a_uniform_pointwise_winner

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/pnt/a04-independent/primary-table-pages-v1/JOURNAL_PDF_PAGE14.png']

[Lean Buthe.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe/v1/Conclusions.lean#L32) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe/v1/formalization.yaml)

[Lean ButheNumerics.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ButheNumerics/v1/Conclusions.lean#L79) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ButheNumerics/v1/formalization.yaml)

[Primary: Theorem2 Eq.(1.5)](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=2)

[Primary: Eq.(6.2)](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=14)

## buthe-table1

For every Table1 row(a,m₋,m₊) and a≤x≤2a: m₋≤(x−ψ(x))/√x≤m₊. At a=2·10¹⁰: −0.75≤(x−ψ(x))/√x≤0.64.

**Domain:** All31 exact source rows and each of their closed[a,2a] intervals, without interpolation beyond the table. The2·10¹⁰ row covers through4·10¹⁰.

**Premises:** Exact published finite table is a named literature input. A04 consumes the entire actual table after a proved equality of all31 tuples.

**Comparison:** Use signed row values before an absolute maximum. Table1 is stronger than the generic0.94 bound on many row intervals. No interpolated or all-height table claim.

**Verdict:** row_dependent_signed_envelope_partial_overlap

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/pnt/a04-independent/A04CanonicalBridge.lean', '/data/ivy-rh-frontier-20261128/pnt/a04-independent/primary-table-pages-v1/JOURNAL_PDF_PAGE15.png']

[Lean Buthe.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe/v1/Conclusions.lean#L32) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe/v1/formalization.yaml)

[Primary: Table1, printed2005/PDF15](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=15)

## buthe-table2-and-J

|li(x)−J(x)|<√x/logx; J(x)=Σk≥1 π(x^(1/k))/k. Table2 bounds (li(x)−J(x))logx/√x row by row.

**Domain:** Büthe2018 Theorem2 J bound2≤x≤10¹⁹; each Table2 row uses its own[a,2a]. Büthe2016 finite-height variant is separately quantified.

**Premises:** Published finite computations retained. J is not π; prime-power corrections must be proved before ordinary-prime conclusions.

**Comparison:** Do not identify J with π or li with Li₂. The difference J−π is approximately√x/logx, the same scale as the displayed error.

**Verdict:** different_observable_not_a_direct_ordinary_pi_comparator

**Actual consumer:** []

[Lean Buthe.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe/v1/Conclusions.lean#L32) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe/v1/formalization.yaml)

[Lean Buthe2016.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe2016/v1/Conclusions.lean#L65) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe2016/v1/formalization.yaml)

[Primary: Theorem2 Eq.(1.8)](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=2)

[Primary: Table2, printed2008/PDF18](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=18)

## lee-nosal

ψ: |ψ(x)−x|≤√x logx[logx/(8π)−(1/(2π)+1.465/logx)loglogx+1.2325]. Also |ψ(x)−x|≤√x logx(logx−loglogx)/(8π), and the same second bound for θ.

**Domain:** Lee–Nosal Thm1.1 ψ x≥11; Thm1.2 ψ x≥101, θ x≥2657. Both real domains, with ordinary RH. Their two ψ formulas cross near logx≈30369.6; the larger-height Thm1.1 branch is not discarded.

**Premises:** Ordinary RH only, as a published theorem; its proof is not claimed to have been newly formalized here.

**Comparison:** The installed refined Schoenfeld θ bound√x logx(logx−2)/(8π),x≥2.3e9, is weaker throughout its domain because loglogx>2 there. Box is compared with BOTH Lee–Nosal branches, under its own extra inputs below.

**Verdict:** published_portfolio_with_explicit_crossovers

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/network/Solutions/RHFrontier.v1/pnt/LeeNosalPortfolio.lean', '/data/ivy-rh-frontier-20261128/network/Solutions/RHFrontier.v1/pnt/EnvelopeComparison.lean']

[Lean Buthe2016.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe2016/v1/Conclusions.lean#L65) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe2016/v1/formalization.yaml)

[Lean SchoenfeldRHTheta.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/SchoenfeldRHTheta/v1/Conclusions.lean#L13) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/SchoenfeldRHTheta/v1/formalization.yaml)

[Lean RHSmoothing.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHSmoothing/v3/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHSmoothing/v3/formalization.yaml)

[Primary: Lee–Nosal Theorems1.1 and1.2](https://arxiv.org/pdf/2312.05628v4#page=2)

## conditional-box

Let L=logx and v=L/2−logL. B(L)=[v²+2(log2)v+1.41742+L]/(2π)+0.14. Then |ψ(x)−x|≤√x B(L).

**Domain:** Every realx≥e³⁵. Earlier recovered CH branch has its separate e³⁴ onset. B(L)+2 is proved smaller than BOTH displayed Lee–Nosal ψ envelopes for every realL≥35.

**Premises:** Ordinary RH PLUS the explicit Box averaged explicit formula, zero-density/moment estimate, and moment contracts. The first two analytic contracts are still named hypotheses, not completed RH-to-Box proofs.

**Comparison:** The gain is mathematically proved once the Box provider is supplied. It is not an improved published RH-only theorem while those analytic obligations remain open; no premise matching is hidden.

**Verdict:** strict_whole_function_comparison_conditional_on_extra_analytic_inputs

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/network/Solutions/RHFrontier.v1/pnt/LeeNosalPortfolio.lean', '/data/ivy-rh-frontier-20261128/network/IEANTN/Nodes/RHSmoothingInputs/v1/Conclusions.lean']

[Lean RHSmoothing.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHSmoothing/v1/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHSmoothing/v1/formalization.yaml)

[Lean RHSmoothing.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHSmoothing/v2/Conclusions.lean#L11) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHSmoothing/v2/formalization.yaml)

[Lean RHSmoothing.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHSmoothing/v3/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHSmoothing/v3/formalization.yaml)

[Primary: Only the comparison functions are the source’s Theorems1.1/1.2; Box is original and conditional](https://arxiv.org/pdf/2312.05628v4#page=2)

## signed-pi

For L≥70, set E=e^(L/2)B(L)/L, P=4.632+0.047(1+4/(L−8))e^(L/2)/L², Q=(e^(L/2)−√(e^(L/2))B(L/2))/L. Then −E−P−R+li(2)≤π(eᴸ)−Li₂(eᴸ)≤E+P−Q+li(2), with exact v6 prime-power remainder R. Here R=min(R₀,R₁), R₀=2(log4)e^(L/2)/L+e^(L/4)/2+e^(L/3)log(L/log2), R₁=[li(e^(L/2))+e^(L/4)B(L/2)/(L/2)+P(L/2)]/2+e^(L/4)/2+e^(L/3)log(L/log2).

**Domain:** Signed v7 every realL≥70. Increments expA<p≤expB for70≤A≤B. Older symmetric v6 ray startsL≥35 and retains the old remainder below70.

**Premises:** Unchanged Box ψ, exact compensated-J profile, and prime-power-feedback providers. Exact current source defines R=min(old remainder, lower-scale full J upper/2+e^(L/4)/2+e^(L/3)log(L/log2)); all lower-scale terms retained.

**Comparison:** Signed upper improves the full v6 bound everywhereL≥70. Correlated interval lower allowance improves the complete symmetric two-endpoint allowance by>4. li(2) remains in each sign and cancels only in differences; J−π is actually controlled.

**Verdict:** strict_gain_over_matched_complete_v6_functions_not_global_best_known

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/network/Solutions/RHFrontier.v1/pnt/SignedPiEnvelope.lean', '/data/ivy-rh-frontier-20261128/network/Solutions/RHFrontier.v1/pnt/PNTNetworkSolutions.lean', '/data/ivy-rh-frontier-20261128/pnt/CANONICAL_NODE_ROOT_MAP_v1.json']

[Lean RHPrimeCounting.v5](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeCounting/v5/Conclusions.lean#L21) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeCounting/v5/formalization.yaml)

[Lean RHPrimeCounting.v6](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeCounting/v6/Conclusions.lean#L26) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeCounting/v6/formalization.yaml)

[Lean RHPrimeCounting.v7](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeCounting/v7/Conclusions.lean#L37) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeCounting/v7/formalization.yaml)

## prime-harmonic

Let r(t)=π(t)−li(t). Exactly Σa<p≤b1/p−log(logb/loga)=r(b)/b−r(a)/a+∫aᵇr(t)/t²dt. Applying the signed bounds at each sign gives strict smaller two-sided full budgets than applying the old symmetric v6 error.

**Domain:** Our theorem: every real e70≤a≤b, arbitrary interval length. Existing Lee–Nosal global Cor1.3 covers all x≥24.4 and therefore all intervals24.4≤a≤b by endpoint subtraction. Lee2026 weighted short-interval Thm1.2 separately covers x≥e20 and√xlogx≤h≤x^(3/4).

**Premises:** Same three existing Box/compensation/feedback providers; no new numerical input or Büthe theta premise.

**Comparison:** New upper budget improves by≥4/a+2Q(logb)/b; lower budget improves by≥(4+2Q(loga))/a. Direct published Lee weighted bounds may be sharper on their allowed short intervals; our all-length theorem is not called a Mertens record. The published full portfolio already covers arbitrary interval lengths: Cor1.3 Eq.(5) implies |Σa<p≤b1/p−log(logb/loga)|≤(3/(8π))(logb/√b+loga/√a). Thus all-length coverage is not by itself a new range advantage. Our comparison with this complete published endpoint bound is unknown; the proved strict gain is only against the matched old v6 Abel expression.

**Verdict:** strict_matched_old_Abel_gain_strongest_published_overlap_unresolved

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/network/Solutions/RHFrontier.v1/pnt/PrimeHarmonic.lean', '/data/ivy-rh-frontier-20261128/pnt/harmonic-build-v1/RESULT.json']

[Lean RHPrimeCounting.v7](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeCounting/v7/Conclusions.lean#L37) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeCounting/v7/formalization.yaml)

[Primary: Global Corollary1.3 Eq.(5)](https://arxiv.org/pdf/2312.05628v4#page=3)

[Primary: Lee weighted short-interval Theorem1.2, f(t)=1/t](https://arxiv.org/pdf/2403.11814v4#page=3)

## gm-latest

Under RH,x≥3: |∫₀ˣ(ψ(t)−t)dt|≤0.0462x√x+1.838x. Old v4 adds1.9851+0.5097/x. For h>0: ψ(x)−x≤h/2+[F(x+h)+F(x)]/h, F(t)=0.0462t√t+1.838t.

**Domain:** All realx≥3, every positive real h; no optimized h is silently assumed.

**Premises:** Latest source primitive is an explicit named RH→bound input; the primitive identity and finite-difference transfer are new kernel proofs.

**Comparison:** At everyx≥3 the primitive envelope is smaller by>1.9851. The same fixed-h actual ψ transport improves by>3.9702/h; no global PNT frontier claim follows from this small improvement alone.

**Verdict:** proved_strict_source_update_and_actual_transport_gain

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/network/Solutions/RHFrontier.v1/pnt/GMLatest.lean', '/data/ivy-rh-frontier-20261128/network/IEANTN/Nodes/GMPrimitiveLatest/v1/Conclusions.lean']

[Lean RHPrimeCounting.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeCounting/v1/Conclusions.lean#L23) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHPrimeCounting/v1/formalization.yaml)

[Lean GMPrimitiveLatest.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/GMPrimitiveLatest/v1/Conclusions.lean#L20) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/GMPrimitiveLatest/v1/formalization.yaml)

[Primary: Grenié–Molteni latest Theorem1.1,Q specialization](https://arxiv.org/pdf/1312.4465v5#page=3)

## signed-zero

Published BW Cor1.3: |N(T)−[T/(2π)log(T/(2π))−T/(2π)]|≤0.12355logT+min(0.06782loglogT+6.25796,0.97933loglogT+2.05854); also≤0.16732logT+min(0.17266loglogT+1.96334,1.61679loglogT+1.40271).

**Domain:** Every realT≥e for both BW bounds. BPT safe input usesT>2π off zero ordinates. N(T) counts0<Imρ≤T with multiplicity. Rosser/CH2 |N−main−7/8|≤0.2logT+2 holdsT≥1.

**Premises:** All zero-count source inputs are unconditional; no RH added. Correct center shift makes upper allowances BW−7/8 and lower allowances BW+7/8. Old theorem1.1 BW branches are retained.

**Comparison:** The new exact all-branch upper minimum improves the correctly centered old signed portfolio by>1/4 for20≤logT≤25; by>0.6 versus the old symmetric three-branch portfolio there. It is not a new Riemann hypothesis assumption or a universal optimal N(T) bound.

**Verdict:** strict_gain_over_already_signed_old_portfolio_on_an_entire_band

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/network/Solutions/RHFrontier.v1/pnt/BellottiWongPortfolio.lean', '/data/ivy-rh-frontier-20261128/network/IEANTN/Nodes/BellottiWongZeroCount/v2/Conclusions.lean']

[Lean ZeroCount.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ZeroCount/v1/Conclusions.lean#L84) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ZeroCount/v1/formalization.yaml)

[Lean BPTOffOrdinate.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/BPTOffOrdinate/v1/Conclusions.lean#L12) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/BPTOffOrdinate/v1/formalization.yaml)

[Lean BellottiWongZeroCount.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/BellottiWongZeroCount/v1/Conclusions.lean#L16) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/BellottiWongZeroCount/v1/formalization.yaml)

[Lean BellottiWongZeroCount.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/BellottiWongZeroCount/v2/Conclusions.lean#L27) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/BellottiWongZeroCount/v2/formalization.yaml)

[Lean ZeroCountEnvelope.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ZeroCountEnvelope/v1/Conclusions.lean#L18) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ZeroCountEnvelope/v1/formalization.yaml)

[Primary: BW Corollary1.3,all4branches](https://arxiv.org/pdf/2412.15470v2#page=3)

[Primary: BPT Corollary1,printed743/PDF4](https://maths-people.anu.edu.au/~brent/pd/rpb274-final.pdf#page=4)

[Primary: CH2 AppendixB LemmaB.1](https://arxiv.org/pdf/2512.15709v1#page=43)

## weighted-zero

Σa<Imρ≤b mρφ(Imρ)≤∫aᵇφ(t)log(t/(2π))/(2π)dt+φ(b)U(logb)+φ(a)V(loga)+∫aᵇ[max(0,−φ′)U(logt)+max(0,φ′)V(logt)]dt, where U,V are the exact signed zero-count minima above.

**Domain:** e≤a≤b;φ continuously differentiable, derivative continuous on the closed interval; endpoint weights nonnegative. Strict matched Rosser budget gain ifφ(b)>0 and20≤logb≤25.

**Premises:** Same unconditional named count inputs; full finite-support/multiplicity/partial-summation proof, not an abstract user-supplied zero sequence.

**Comparison:** New whole budget+φ(b)/4 is strictly below the same Rosser absolute-derivative budget. Exact Ioc endpoint convention and both signs are used.

**Verdict:** actual_downstream_weighted_consumer_with_a_quantified_strict_gain

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/network/Solutions/RHFrontier.v1/pnt/SignedZeroStieltjes.lean', '/data/ivy-rh-frontier-20261128/network/Solutions/RHFrontier.v1/pnt/PNTNetworkSolutions.lean']

[Lean BellottiWongZeroCount.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/BellottiWongZeroCount/v2/Conclusions.lean#L27) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/BellottiWongZeroCount/v2/formalization.yaml)

[Lean CMSZeroSummation.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/CMSZeroSummation/v1/Conclusions.lean#L19) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/CMSZeroSummation/v1/formalization.yaml)

[Primary: Source count input Corollary1.3; weighted theorem is an original proved bridge](https://arxiv.org/pdf/2412.15470v2#page=3)

## a11-rounding

For A=e¹⁸,B=e²⁰,φ(t)=(20−logt)/2 and E=ΣA<Imρ≤B mρφ(Imρ)−∫Aᴮφ(t)log(t/(2π))/(2π)dt: −9.491≤E≤9.381. Both signed endpoint/integral budgets improve by at least0.449.

**Domain:** One exact fixed all-real ramp interval[e¹⁸,e²⁰]; integer-valued actual N(T), not a postulated simple-zero sequence. Separate optional finite279 consequence retains the CH2 small-range input.

**Premises:** Only exact BPT off-ordinate and full BW Cor1.3 count contracts; formal right-limit extension handles ordinates. No RH for the ramp result and no new numerical input.

**Comparison:** Uses u−u¹⁹≤u and its mean9/20, with a proved C1 periodic antiderivative and explicit0.001 endpoint loss. No claim of global originality/optimality or overall exposure superiority.

**Verdict:** independently_verified_new_rounding_gain_over_the_signed_baseline

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/pnt/a11-independent/A11_INDEPENDENT_MATH_SOURCE_RESOURCE_RECEIPT_v1.json', '/data/ivy-rh-frontier-20261128/pnt/a11-independent/A11CanonicalBridge.lean']

[Lean BPTOffOrdinate.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/BPTOffOrdinate/v1/Conclusions.lean#L12) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/BPTOffOrdinate/v1/formalization.yaml)

[Lean BellottiWongZeroCount.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/BellottiWongZeroCount/v2/Conclusions.lean#L27) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/BellottiWongZeroCount/v2/formalization.yaml)

[Primary: Actual BW count input Corollary1.3](https://arxiv.org/pdf/2412.15470v2#page=3)

[Primary: Actual safe off-ordinate BPT input Corollary1](https://maths-people.anu.edu.au/~brent/pd/rpb274-final.pdf#page=4)

## a04-plateau

Exactly θ(b)−θ(a)=ψ(b)−ψ(a) on the finite prime-power plateau. Table1 alone then gives prime p∈(a,a+1.390173√a) on the tight slab, and p∈(a,a+1.391√a) on the wider slab.

**Domain:** Plateau2·10¹⁰≤a≤b≤20004990720; tight a≤20004794000; wide a≤39999721000 with common lower2·10¹⁰.

**Premises:** Only the actual complete published Table1 input for the prime windows. Plateau arithmetic has no analytic premise. The separately refuted real θ bound is unused. No new source-first PV claim.

**Comparison:** Published RS gives p∈(a,a+a/28313999], and throughout2·10¹⁰≤a≤4·10¹⁰, a/28313999<1413<1.390173√a. Thus both A04 prime-window claims are substantially weaker than an existing published independent computation. The correlation mechanism is the contribution.

**Verdict:** valid_Table1_only_transfer_but_published_prime_gap_benchmark_dominates

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/pnt/a04-independent/A04_INDEPENDENT_MATH_SOURCE_RESOURCE_RECEIPT_v1.json', '/data/ivy-rh-frontier-20261128/pnt/a04-independent/A04CanonicalBridge.lean']

[Lean Buthe.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe/v1/Conclusions.lean#L32) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe/v1/formalization.yaml)

[Lean RamareSaouter2003.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RamareSaouter2003/v1/Conclusions.lean#L32) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RamareSaouter2003/v1/formalization.yaml)

[Primary: Actual Table1](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=15)

[Primary: Named Ramaré–Saouter Theorem3,printed13/PDF4; exact journal locator recovered, superseding old metadata Corollary1 note](https://doi.org/10.1016/S0022-314X(02)00029-X)

## finite-height-rh

Büthe finite-height: |ψ−x|≤√x(logx)²/(8π), |θ−x|≤√x(logx)²/(8π), |π−li|≤√xlogx/(8π), only within the exact height-dependent range. CH2 finite-height centered ψ bound has πx/(T−1)+C_T√x with its exact mainFactor(T).

**Domain:** Büthe ψx>59,θx>599,ordinaryπx>2657; each additionally satisfies withinRange(T,x). CH2 T≥10⁷, x>max(T,10⁹). Actual whole-ray fixed-height corollary has its separately provedx≥1 domain.

**Premises:** Finite-height RH and the named source statements, not full ordinary RH; do not extrapolate the finite-height range or drop the main-factor correction.

**Comparison:** Lee–Nosal ordinary-RH asymptotics and these fixed finite-height statements are not interchangeable premises. Exact withinRange definitions and source tables are preserved in the canonical-clause appendix.

**Verdict:** different_hypothesis_and_range_class_no_unqualified_dominance

**Actual consumer:** []

[Lean Buthe2016.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe2016/v1/Conclusions.lean#L65) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Buthe2016/v1/formalization.yaml)

[Lean CH2.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/CH2/v1/Conclusions.lean#L96) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/CH2/v1/formalization.yaml)

[Primary: Author version of Büthe2016 Theorem2/Eqs.(7.1),(7.2); named journal identity remains separately recorded](https://arxiv.org/pdf/1410.7015v4)

[Primary: CH2 Corollaries1.2/1.3](https://arxiv.org/pdf/2512.15709v1)

## qrh-density

QRH density example: Eψ(x)≤0.01310x^(−1/8) forx≥e³⁰⁰, with exact finite-height CH2 minimum retained. Later moment example: Eψ,Eπ≤0.008848544x^(−1/8); same-premise ordinary-kernel direct-vector control0.008732871x^(−1/8).

**Domain:** Each exact density-frontier row has its own onset. Moment bounds startx≥e³⁰⁰; future profile has every real logarithmic onsetL≥330. Eπ=|π−Li₂|/(x/logx), not PV-li relative error.

**Premises:** QRH seven-eighths zero-freeness, retained finite-height RH/density inputs and named analytic/numerical providers. Ordinary RH is a strictly different hypothesis class. Kernel control is not source-first PV.

**Comparison:** Preserve all fixed rows, algorithms and assumptions; no table point is silently upgraded to an all-ray bound. No claim that these conditional results dominate ordinary-RH Lee–Nosal.

**Verdict:** conditional_historical_portfolio_global_same_premise_frontier_unknown

**Actual consumer:** []

[Lean QRHCH2.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHCH2/v1/Conclusions.lean#L24) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHCH2/v1/formalization.yaml)

[Lean QRHCH2.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHCH2/v2/Conclusions.lean#L15) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHCH2/v2/formalization.yaml)

[Lean QRHCH2.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHCH2/v3/Conclusions.lean#L13) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHCH2/v3/formalization.yaml)

[Lean QRHCH2.v4](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHCH2/v4/Conclusions.lean#L13) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHCH2/v4/formalization.yaml)

[Lean QRHCH2.v5](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHCH2/v5/Conclusions.lean#L13) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHCH2/v5/formalization.yaml)

[Lean QRHCH2.v6](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHCH2/v6/Conclusions.lean#L12) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHCH2/v6/formalization.yaml)

[Lean QRHPropagation.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHPropagation/v1/Conclusions.lean#L15) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHPropagation/v1/formalization.yaml)

[Lean QRHPropagation.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHPropagation/v2/Conclusions.lean#L15) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHPropagation/v2/formalization.yaml)

[Lean QRHPropagation.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHPropagation/v3/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/QRHPropagation/v3/formalization.yaml)

[Lean MomentPNT.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/MomentPNT/v1/Conclusions.lean#L12) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/MomentPNT/v1/formalization.yaml)

[Primary: CH2 source; the seven-eighths/density/moment transfer is original, not printed in CH2](https://arxiv.org/pdf/2512.15709v1)

## fks-classical

Classical format E(x)≤A(logx/R)^B exp(−C√(logx/R)); finite relative bounds and exact table rows retain their own constants and onsets. Theta→pi uses the full μ correction and its second onsetx₁.

**Domain:** Exact per-clause domains in the frozen canonical table; in particular Theorem3 requiresx₁≥max(x₀,exp((1+C/(2√R))²)) and C/(2√R)≤√logx₀.

**Premises:** Unconditional zero-free/density and finite computational source inputs versus separate QRH-updated branches. No theorem is asserted merely from a canonical Prop definition.

**Comparison:** Do not compare classical, power-saving and RH envelopes by their leading coefficient alone. Evaluate complete functions on the exact common domains and equal provider classes; no global dominance certificate is supplied for these inherited rows.

**Verdict:** whole_portfolio_optimality_unknown_exact_claims_preserved

**Actual consumer:** []

[Lean FKS.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS/v1/Conclusions.lean#L60) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS/v1/formalization.yaml)

[Lean FKS.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS/v2/Conclusions.lean#L74) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS/v2/formalization.yaml)

[Lean FKS.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS/v3/Conclusions.lean#L17) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS/v3/formalization.yaml)

[Lean FKS2.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v1/Conclusions.lean#L57) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v1/formalization.yaml)

[Lean FKS2.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v2/Conclusions.lean#L96) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v2/formalization.yaml)

[Lean FKS2.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v3/Conclusions.lean#L12) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v3/formalization.yaml)

[Lean FKS2.v4](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v4/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v4/formalization.yaml)

[Lean FKS2.v5](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v5/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v5/formalization.yaml)

[Lean FKS2.v6](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v6/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v6/formalization.yaml)

[Lean FKS2.v7](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v7/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v7/formalization.yaml)

[Lean FKS2.v8](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v8/Conclusions.lean#L12) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v8/formalization.yaml)

[Lean FKS2.v9](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v9/Conclusions.lean#L9) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2/v9/formalization.yaml)

[Primary: Named FKS2 journal; unresolved inherited row locators remain pending](https://doi.org/10.1007/s40993-023-00454-w)

## fks-known-correction

Old source capν≤6.3376·10⁻⁷ is false; independently ν lies between6.33809·10⁻⁷ and6.33810·10⁻⁷. The live upstream already supplies a corrected6.3381·10⁻⁷ cap and a refutation of the old cap.

**Domain:** The fixed FKS2 ν_asymp parameter tuple atx₀=e³⁰. Larger safe cap6.339·10⁻⁷ still yields multiplier<121.0961.

**Premises:** No retrospective primary-success change or novelty claim. Old selected statements and proofs are preserved and must not be used as accepted true inputs.

**Comparison:** This is not a newly discovered Lean-vs-paper mismatch. Correct consumer routing is a separate obligation from possession of the corrected cap.

**Verdict:** known_source_side_falsehood_already_corrected_upstream

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/pnt/FKS_MULTIPLIER_INDEPENDENT_v2_o0.json']

[Lean FKS2Numerics.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2Numerics/v1/Conclusions.lean#L102) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FKS2Numerics/v1/formalization.yaml)

[Lean FKS2NuAsymp.v1](https://github.com/teorth/IEANTN/blob/e25e4f8ac0da83e02286f835b9c10e9310b4097d/IEANTN/Nodes/FKS2NuAsymp/v1/Conclusions.lean#L43) / [canonical Blueprint correspondence](https://github.com/teorth/IEANTN/blob/e25e4f8ac0da83e02286f835b9c10e9310b4097d/IEANTN/Nodes/FKS2NuAsymp/v1/formalization.yaml)

[Primary: Named FKS2 paper Eq.(27)/Corollary14](https://doi.org/10.1007/s40993-023-00454-w)

[Primary: Exact retained author PDF used for the displayed Eq.(27)/Corollary14 page8 image](https://arxiv.org/pdf/2206.12557v2#page=8)

## population-fixed-and-eventual

New attained population line c(α)=0.9438+1.1199α. Retained Gaussian branch cε(α)=(20582561296/24680948495)(1+2α)+ε, ε>0. The new envelope is the literal minimum with every retained old curve and analytic-family branch.

**Domain:** For each fixedα≥0 and eachpositiveε, eventualx has more thanα√x primes in its stated half-open window. No common finite onset follows from the eventual quantifier. Adaptive claims have their original nested eventual quantifiers.

**Premises:** Same named CMS/BR/RH inputs; new fixed profile consumes the source-first C/FFT/roundoff/norm provider. Gaussian/analytic branches remain separately kernel analytical, not mislabeled PV.

**Comparison:** The exact old-fixed/Gaussian envelope improves precisely for92738255/385757839<α<5436/1597 whenε≥0. Atα=1 the new attained coefficient is2.0637. This is different from the explicit1423-onset density coefficient2.14891875.

**Verdict:** strict_installed_portfolio_gain_on_a_proved_density_interval_not_global_optimality

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/network/IEANTN/Nodes/RHWeightedPopulation/v3/Conclusions.lean', '/data/ivy-rh-frontier-20261128/network/Solutions/RHFrontier.v1/gaps/PopulationGaussianEnvelope.lean']

[Lean RHWeightedPopulation.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHWeightedPopulation/v1/Conclusions.lean#L19) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHWeightedPopulation/v1/formalization.yaml)

[Lean RHWeightedPopulation.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHWeightedPopulation/v2/Conclusions.lean#L13) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHWeightedPopulation/v2/formalization.yaml)

[Lean RHWeightedPopulation.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHWeightedPopulation/v3/Conclusions.lean#L37) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHWeightedPopulation/v3/formalization.yaml)

[Lean RHAsymptoticGaussian.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHAsymptoticGaussian/v1/Conclusions.lean#L7) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHAsymptoticGaussian/v1/formalization.yaml)

[Lean RHAsymptoticGaussian.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHAsymptoticGaussian/v2/Conclusions.lean#L12) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHAsymptoticGaussian/v2/formalization.yaml)

[Lean RHAsymptoticGaussian.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHAsymptoticGaussian/v3/Conclusions.lean#L12) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHAsymptoticGaussian/v3/formalization.yaml)

[Lean RHAsymptoticGaussian.v4](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHAsymptoticGaussian/v4/Conclusions.lean#L12) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHAsymptoticGaussian/v4/formalization.yaml)

[Lean RHAnalyticFlatPopulation.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHAnalyticFlatPopulation/v1/Conclusions.lean#L18) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHAnalyticFlatPopulation/v1/formalization.yaml)

[Primary: CMS functional/population source inputs; not the original new curve](https://arxiv.org/pdf/1708.04122v2)

[Primary: BRv2 norm/strip source input; new curve is a project derivation](https://zenodo.org/records/24429650)

## finite-gap-evolution

Canonical finite branches:0.8√xlogx through e¹⁸² fromx=4;0.74 through e⁶⁷ fromx=11;0.75 through e⁷⁶ fromx=11. Supplemental independently replayed D13 gives0.8 through e¹⁹²,0.79722 through e¹⁸⁰,0.798 through e¹⁸³,0.801 through e¹⁹⁶.

**Domain:** All real intervals and strict prime endpoints as stated. D13 actual prime count>√x/(1000logx)−1 on e⁴²≤x≤e¹⁹² needs no historical finite-gap input; its whole finite prime-window conclusion retains the original small-range input.

**Premises:** Unchanged seven analytic source inputs, BR norm identity, ordinary RH, original actual Fap source facts, and historical finite-gap provider where needed. New signed-log cap is separately source-linked; no new unverified premise.

**Comparison:** This is not a global0.8 theorem. Malko and other global conditional bounds have different widths and original finite evidence. Future D18 actual-provider acceptance remains pending and is not counted as complete.

**Verdict:** actual_finite_range_gain_with_same_inputs_global_competitor_unknown_outside_domains

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/gaps/dilated-consumer-stage-v1/AUDIT_RESULT_v1.json', '/data/ivy-rh-frontier-20261128/pv/root-d13-actual-provider-isolated-v1/run/RESULT.json']

[Lean RHFiniteAffineIntervals.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHFiniteAffineIntervals/v1/Conclusions.lean#L18) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHFiniteAffineIntervals/v1/formalization.yaml)

[Lean RHFiniteAffineIntervals.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHFiniteAffineIntervals/v2/Conclusions.lean#L18) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHFiniteAffineIntervals/v2/formalization.yaml)

[Lean RHFiniteAffineIntervals.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHFiniteAffineIntervals/v3/Conclusions.lean#L18) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHFiniteAffineIntervals/v3/formalization.yaml)

[Lean RHFiniteAffineIntervals.v4](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHFiniteAffineIntervals/v4/Conclusions.lean#L18) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHFiniteAffineIntervals/v4/formalization.yaml)

[Lean FapSignedLogMoment.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FapSignedLogMoment/v1/Conclusions.lean#L17) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FapSignedLogMoment/v1/formalization.yaml)

[Lean FapSignedLogMoment.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FapSignedLogMoment/v2/Conclusions.lean#L17) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/FapSignedLogMoment/v2/formalization.yaml)

[Primary: CMS source inputs; new finite ray lengths are original source-fact consumers](https://arxiv.org/pdf/1708.04122v2)

[Primary: BRv2 analytic norm/strip input](https://zenodo.org/records/24429650)

## published-prime-gap

Malko: for every realx≥4 there is a prime in(x,x+0.851051124384193√xlogx].

**Domain:** Fullx≥4 ray; right endpoint is closed. To infer a strict-open bound without endpoint arithmetic use any c>0.851051124384193, not equality.

**Premises:** Published ordinary-RH result. The supplied author Lean theorem additionally exposes IntegralBounds,FiniteData and RH→ExplicitBounds as named inputs; their presence is not a completed RH-only Lean proof.

**Comparison:** The tiny0.851051124376498 numerical functional scout is not an accepted new ANT/Lean/PV theorem and is excluded from the frontier. No unqualified strict-open claim at the printed equality coefficient.

**Verdict:** external_benchmark_with_endpoint_and_formalization_limits

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/gaps/PRIMARY_SOURCE_DOWNLOADS_v1.json', '/data/ivy-rh-frontier-20261128/gaps/LATEST_SOURCE_VERSION_CHECK_v1.json', '/data/ivy-rh-frontier-20261128/gaps/malko-original-reproduction-v1/RESULT.json']

[Lean RHGlobalAffineIntervals.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHGlobalAffineIntervals/v1/Conclusions.lean#L17) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHGlobalAffineIntervals/v1/formalization.yaml)

[Lean RHOnePrimeEvolution.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHOnePrimeEvolution/v1/Conclusions.lean#L21) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/RHOnePrimeEvolution/v1/formalization.yaml)

[Primary: Malko Theorem1,source supplement main.tex label thm:prime,line38](https://zenodo.org/records/24545692)

## power-and-arithmetic-consumers

Exact complete per-clause formulas are enumerated in OWNER_PNT_FRONTIER.csv/JSON, including actual (n,n+1) power endpoints, strict counts, nth-prime indexing, log(lcm≤n)=ψ(n), and log(primorial≤n)=θ(n) where used.

**Domain:** No shared onset is invented across these heterogeneous consumers. Natural versus real parameters, finite seams, whole-ray bounds and eventual clauses remain explicit in the literal formulas.

**Premises:** Each row preserves all exact declared providers. Inherited MobiusRH power_bound explicitly remains an unresolved analytic proposal; its conditional weighted consumer is not a completed RH→Möbius theorem.

**Comparison:** An earlier-onset or lower-coefficient result is not called uniformly best without its complete comparison. In particular cube/population routes inheriting the false all-real Büthe upper input need their own integer/slack repair before unconditional evidence acceptance; the new population/index v2 repair is not silently assumed to rewrite every old caller.

**Verdict:** enumerated_actual_consumers_with_unknown_complete_Pareto_frontier

**Actual consumer:** []

[Lean PrimePowerPopulation.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimePowerPopulation/v1/Conclusions.lean#L12) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimePowerPopulation/v1/formalization.yaml)

[Lean PrimePowerPopulation.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimePowerPopulation/v2/Conclusions.lean#L14) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimePowerPopulation/v2/formalization.yaml)

[Lean ThetaCubePopulation.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ThetaCubePopulation/v1/Conclusions.lean#L11) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ThetaCubePopulation/v1/formalization.yaml)

[Lean ThetaCubePopulation.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ThetaCubePopulation/v2/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ThetaCubePopulation/v2/formalization.yaml)

[Lean ThetaCubePopulation.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ThetaCubePopulation/v3/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/ThetaCubePopulation/v3/formalization.yaml)

[Lean PrimeQuantile.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimeQuantile/v1/Conclusions.lean#L11) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimeQuantile/v1/formalization.yaml)

[Lean PrimeQuantile.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimeQuantile/v2/Conclusions.lean#L11) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimeQuantile/v2/formalization.yaml)

[Lean PrimeQuantile.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimeQuantile/v3/Conclusions.lean#L11) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimeQuantile/v3/formalization.yaml)

[Lean PrimeQuantile.v4](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimeQuantile/v4/Conclusions.lean#L14) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/PrimeQuantile/v4/formalization.yaml)

[Lean Primorial.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Primorial/v1/Conclusions.lean#L12) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Primorial/v1/formalization.yaml)

[Lean Primorial.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Primorial/v2/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Primorial/v2/formalization.yaml)

[Lean Primorial.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Primorial/v3/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Primorial/v3/formalization.yaml)

[Lean Primorial.v4](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Primorial/v4/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Primorial/v4/formalization.yaml)

[Lean Lcm.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Lcm/v1/Conclusions.lean#L42) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Lcm/v1/formalization.yaml)

[Lean Lcm.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Lcm/v2/Conclusions.lean#L71) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Lcm/v2/formalization.yaml)

[Lean Lcm.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Lcm/v3/Conclusions.lean#L12) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Lcm/v3/formalization.yaml)

[Lean Lcm.v4](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Lcm/v4/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Lcm/v4/formalization.yaml)

[Lean Lcm.v5](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Lcm/v5/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Lcm/v5/formalization.yaml)

[Lean Lcm.v6](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Lcm/v6/Conclusions.lean#L10) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Lcm/v6/formalization.yaml)

[Lean Goldbach.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Goldbach/v1/Conclusions.lean#L47) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Goldbach/v1/formalization.yaml)

[Lean Goldbach.v2](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Goldbach/v2/Conclusions.lean#L13) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Goldbach/v2/formalization.yaml)

[Lean Goldbach.v3](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Goldbach/v3/Conclusions.lean#L16) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/Goldbach/v3/formalization.yaml)

[Lean MertensRH.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/MertensRH/v1/Conclusions.lean#L15) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/MertensRH/v1/formalization.yaml)

[Lean MobiusRH.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/MobiusRH/v1/Conclusions.lean#L17) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/MobiusRH/v1/formalization.yaml)

## lee-nosal-global-mertens

Under ordinary RH: |Σp≤x(logp)/p−logx−E|≤3(logx)²/(8π√x),x≥43.1; |Σp≤x1/p−loglogx−B|≤3logx/(8π√x),x≥24.4. Here E is the log-weighted Mertens constant and B is the reciprocal-prime Mertens constant.

**Domain:** All real x≥43.1 or24.4 respectively; after endpoint subtraction every24.4≤a≤b.

**Premises:** Ordinary RH and the literal published Cor1.3; no Box, QRH, native computation or numerical anchor is needed for this comparator. The publication is a named source input, not a newly proved Lean theorem here.

**Comparison:** For R(x)=Σp≤x1/p−loglogx−B, exactly D(a,b)=R(b)−R(a) because a<p≤b. Hence |D(a,b)|≤|R(b)|+|R(a)|≤(3/(8π))(logb/√b+loga/√a). B cancels. This full-domain source is distinct from the more specialized weighted short-interval theorem.

**Verdict:** Missing published comparator recovered; comparison with new conditional Box harmonic expression remains unknown.

**Actual consumer:** ['/data/ivy-rh-frontier-20261128/pnt/sources/lee_nosal_v4.pdf']

[Lean MertensRH.v1](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/MertensRH/v1/Conclusions.lean#L15) / [canonical Blueprint correspondence](https://github.com/hs-chae/IEANTN_test/blob/14740ff7ce3534902ceabe76914fea4891d6eb05/IEANTN/Nodes/MertensRH/v1/formalization.yaml)

[Primary: Corollary1.3,Eqs.(4),(5),PDF3](https://arxiv.org/pdf/2312.05628v4#page=3)

