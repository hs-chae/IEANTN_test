# Linked PNT quantitative comparisons

The original24-card snapshot is preserved. This final reading view includes the recovered global Lee–Nosal Mertens comparator and explicitly separates canonical nodes from unregistered new consumers. This is not an exhaustive best-known-result or completed all-source-audit claim.

## Both signs of actual ψ−x

|ψ(x)−x| ≤ 0.8033√x; published comparator: −0.8 ≤ (x−ψ(x))/√x ≤ 0.81.

**Domain:** New: every real101≤x≤12000. Published Eq.6.2: every real100≤x≤5·10¹⁰.

**Inputs:** New finite result has no analytic/RH input; actual C→AST→execution→correctness→real-cell consumer. Published comparator retains its original literature-backed computation.

**Source:** Büthe, Math.Comp.87(2018), Eq.(6.2), printed2004/PDF14; new original source-first finite computation.

**Verdict:** strict_improvement_of_the_two_sided_constant_on_the_common_domain. 0.8033<0.81. The new x−ψ upper bound is stronger by0.0067√x. The published lower x−ψ bound−0.8 is stronger than−0.8033, so retain the signed intersection [−0.8,0.8033]. No global best-known claim.

- [Büthe Eq.(6.2), printed2004/PDF14](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=14)
- [FinitePsiSource.v1 Lean](../../../../IEANTN/Nodes/FinitePsiSource/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FinitePsiSource/v1/formalization.yaml)
- [ButheNumerics.v1 Lean](../../../../IEANTN/Nodes/ButheNumerics/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/ButheNumerics/v1/formalization.yaml)

## Upper θ−x only

θ(x)−x ≤ 0.8033√x. Existing published signed bound: θ(x)−x < −0.05√x.

**Domain:** New101≤x≤12000; strict published bound1≤x≤10¹⁹. The published bound dominates throughout the entire new101..12000 domain.

**Inputs:** New uses ψ and θ≤ψ; comparator is Büthe Eq.(1.7), distinct from the refuted Eq.(1.6).

**Source:** Büthe Theorem2 Eq.(1.7), printed1992/PDF2; FinitePsiSource.v1.theta_upper_08033.

**Verdict:** dominated_on_overlap. −0.05√x < +0.8033√x for positive x. This is a valid downstream consumer, not a new θ-upper frontier.

- [Büthe Theorem2 Eq.(1.7), printed1992/PDF2](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=2)
- [FinitePsiSource.v1 Lean](../../../../IEANTN/Nodes/FinitePsiSource/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FinitePsiSource/v1/formalization.yaml)
- [Buthe.v1 Lean](../../../../IEANTN/Nodes/Buthe/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Buthe/v1/formalization.yaml)

## Claimed upper x−θ on all real points

Published and installed: x−θ(x) ≤ 1.95√x. Kernel counter: 1.95√(2853/2) < 2853/2−θ(2853/2).

**Domain:** Claimed1423≤x≤10¹⁹; counterx=1426.5 lies inside. θ(x)=Σp≤x logp, so there is no prime-endpoint ambiguity.

**Inputs:** The refutation uses no analytic or numerical source premise; finite prime/log inequalities are kernel checked. The published source is faithfully transcribed.

**Source:** Büthe Theorem2 Eq.(1.6), printed1992/PDF2, with θ definition Eq.(1.4). Current selected and upstream canonical statements agree.

**Verdict:** refuted_source_statement_not_a_Lean_transcription_mismatch. This false all-real input cannot be used as evidence for an RH consequence. It does not by itself refute the population/count conclusions. We repair those derivations from a weaker integer source fragment plus a proved interpolation allowance.

- [Büthe Theorem2 Eq.(1.6) and definition Eq.(1.4), printed1992/PDF2](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=2)
- [Buthe.v1 Lean](../../../../IEANTN/Nodes/Buthe/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Buthe/v1/formalization.yaml)

## Finite θ input and actual prime population/index consumers

Integer input n−θ(n)≤1.95√n ⇒ real y−θ(y)≤1.95√y+1. Count: ((8c/9)−0.91015+4.2/logx)√x < #{p prime:x<p<x+c√xlogx}.

**Domain:** Integer premise1423≤n≤10¹⁹. Count c∈[1.03,16],x≥e¹⁰; entire smaller family c∈[1.03,3],x≥1423. Shifted density-one window width2.14891875√xlogx−4.725√x contains>√x primes for every x≥1423.

**Inputs:** Retains the weaker integer restriction of the printed source as an explicit unproved literature premise, the separate true signed lower source input0.05√x<x−θ(x), and the unchanged original RH tail/provider assumptions. The real interpolation+1 is formally proved, not silently dropped.

**Source:** Büthe Theorem2 Eqs.(1.6),(1.7), printed1992/PDF2, plus original IntegerThetaPopulation/PopulationSlack1423 derivations and canonical v2 wrappers.

**Verdict:** same_conclusions_from_a_weaker_input_with_an_explicit_unit_allowance. The old v1 false real premise is superseded. The new conditional theorem is stronger as an implication because its premise is weaker. It does not prove the integer literature input or establish an optimal population coefficient.

- [Weaker integer restriction of Eq.(1.6), and separate Eq.(1.7); real+1 interpolation is an original proved bridge](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=2)
- [ButheIntegerInput.v1 Lean](../../../../IEANTN/Nodes/ButheIntegerInput/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/ButheIntegerInput/v1/formalization.yaml)
- [PrimePopulationFrontier.v1 Lean](../../../../IEANTN/Nodes/PrimePopulationFrontier/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/PrimePopulationFrontier/v1/formalization.yaml)
- [PrimePopulationFrontier.v2 Lean](../../../../IEANTN/Nodes/PrimePopulationFrontier/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/PrimePopulationFrontier/v2/formalization.yaml)
- [RHPrimeIndexFrontier.v1 Lean](../../../../IEANTN/Nodes/RHPrimeIndexFrontier/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHPrimeIndexFrontier/v1/formalization.yaml)
- [RHPrimeIndexFrontier.v2 Lean](../../../../IEANTN/Nodes/RHPrimeIndexFrontier/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHPrimeIndexFrontier/v2/formalization.yaml)

## Full finite ψ envelope

|x−ψ(x)|≤0.94√x; Eq.6.2 sharper signed envelope−0.8√x≤x−ψ(x)≤0.81√x.

**Domain:** Full0.94:11<x≤10¹⁹. Sharper signed Eq.6.2 only100≤x≤5·10¹⁰. Table1 has its own row intervals, retained separately.

**Inputs:** Published computational source claims, not new source-first proofs of the entire stated range.

**Source:** Büthe Theorem2 Eq.(1.5), printed1992/PDF2; Eq.(6.2), printed2004/PDF14.

**Verdict:** retain_piecewise_signed_portfolio_not_a_uniform_pointwise_winner. Never propagate0.81 to arbitrary child or main arguments above5·10¹⁰. Retain0.94 outside the sharper range and the exact Table1 rows where available. New finite0.8033 is a local additional branch.

- [Theorem2 Eq.(1.5)](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=2)
- [Eq.(6.2)](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=14)
- [Buthe.v1 Lean](../../../../IEANTN/Nodes/Buthe/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Buthe/v1/formalization.yaml)
- [ButheNumerics.v1 Lean](../../../../IEANTN/Nodes/ButheNumerics/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/ButheNumerics/v1/formalization.yaml)

## Actual directional ψ table

For every Table1 row(a,m₋,m₊) and a≤x≤2a: m₋≤(x−ψ(x))/√x≤m₊. At a=2·10¹⁰: −0.75≤(x−ψ(x))/√x≤0.64.

**Domain:** All31 exact source rows and each of their closed[a,2a] intervals, without interpolation beyond the table. The2·10¹⁰ row covers through4·10¹⁰.

**Inputs:** Exact published finite table is a named literature input. A04 consumes the entire actual table after a proved equality of all31 tuples.

**Source:** Büthe Table1, printed2005/PDF15. The legacy node documentation incorrectly groups its caption with Eq.6.2; the contracts are separate.

**Verdict:** row_dependent_signed_envelope_partial_overlap. Use signed row values before an absolute maximum. Table1 is stronger than the generic0.94 bound on many row intervals. No interpolated or all-height table claim.

- [Table1, printed2005/PDF15](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=15)
- [Buthe.v1 Lean](../../../../IEANTN/Nodes/Buthe/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Buthe/v1/formalization.yaml)

## Riemann prime count J versus ordinary π

|li(x)−J(x)|<√x/logx; J(x)=Σk≥1 π(x^(1/k))/k. Table2 bounds (li(x)−J(x))logx/√x row by row.

**Domain:** Büthe2018 Theorem2 J bound2≤x≤10¹⁹; each Table2 row uses its own[a,2a]. Büthe2016 finite-height variant is separately quantified.

**Inputs:** Published finite computations retained. J is not π; prime-power corrections must be proved before ordinary-prime conclusions.

**Source:** Büthe2018 Theorem2 Eq.(1.8), printed1992/PDF2 and Table2; Büthe2016 Theorem2 Eq.(7.1).

**Verdict:** different_observable_not_a_direct_ordinary_pi_comparator. Do not identify J with π or li with Li₂. The difference J−π is approximately√x/logx, the same scale as the displayed error.

- [Theorem2 Eq.(1.8)](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=2)
- [Table2, printed2008/PDF18](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=18)
- [Buthe.v1 Lean](../../../../IEANTN/Nodes/Buthe/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Buthe/v1/formalization.yaml)
- [Buthe2016.v1 Lean](../../../../IEANTN/Nodes/Buthe2016/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Buthe2016/v1/formalization.yaml)

## Strong published ordinary-RH ψ/θ benchmarks

ψ: |ψ(x)−x|≤√x logx[logx/(8π)−(1/(2π)+1.465/logx)loglogx+1.2325]. Also |ψ(x)−x|≤√x logx(logx−loglogx)/(8π), and the same second bound for θ.

**Domain:** Lee–Nosal Thm1.1 ψ x≥11; Thm1.2 ψ x≥101, θ x≥2657. Both real domains, with ordinary RH. Their two ψ formulas cross near logx≈30369.6; the larger-height Thm1.1 branch is not discarded.

**Inputs:** Ordinary RH only, as a published theorem; its proof is not claimed to have been newly formalized here.

**Source:** Lee–Nosal arXiv2312.05628v4 (2Oct2025), JNT283(2026), Theorems1.1 and1.2. DOI10.1016/j.jnt.2025.12.003.

**Verdict:** published_portfolio_with_explicit_crossovers. The installed refined Schoenfeld θ bound√x logx(logx−2)/(8π),x≥2.3e9, is weaker throughout its domain because loglogx>2 there. Box is compared with BOTH Lee–Nosal branches, under its own extra inputs below.

- [Lee–Nosal Theorems1.1 and1.2](https://arxiv.org/pdf/2312.05628v4#page=2)
- [Buthe2016.v1 Lean](../../../../IEANTN/Nodes/Buthe2016/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Buthe2016/v1/formalization.yaml)
- [SchoenfeldRHTheta.v1 Lean](../../../../IEANTN/Nodes/SchoenfeldRHTheta/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/SchoenfeldRHTheta/v1/formalization.yaml)
- [RHSmoothing.v3 Lean](../../../../IEANTN/Nodes/RHSmoothing/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHSmoothing/v3/formalization.yaml)

## Actual ψ with complete Box function

Let L=logx and v=L/2−logL. B(L)=[v²+2(log2)v+1.41742+L]/(2π)+0.14. Then |ψ(x)−x|≤√x B(L).

**Domain:** Every realx≥e³⁵. Earlier recovered CH branch has its separate e³⁴ onset. B(L)+2 is proved smaller than BOTH displayed Lee–Nosal ψ envelopes for every realL≥35.

**Inputs:** Ordinary RH PLUS the explicit Box averaged explicit formula, zero-density/moment estimate, and moment contracts. The first two analytic contracts are still named hypotheses, not completed RH-to-Box proofs.

**Source:** Original RHSmoothingInputs.v1/v2, Vocabulary.RHSmoothing and RHSmoothing.v2/v3; Lee–Nosal Theorems1.1/1.2 supply external comparison functions.

**Verdict:** strict_whole_function_comparison_conditional_on_extra_analytic_inputs. The gain is mathematically proved once the Box provider is supplied. It is not an improved published RH-only theorem while those analytic obligations remain open; no premise matching is hidden.

- [Only the comparison functions are the source’s Theorems1.1/1.2; Box is original and conditional](https://arxiv.org/pdf/2312.05628v4#page=2)
- [RHSmoothing.v1 Lean](../../../../IEANTN/Nodes/RHSmoothing/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHSmoothing/v1/formalization.yaml)
- [RHSmoothing.v2 Lean](../../../../IEANTN/Nodes/RHSmoothing/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHSmoothing/v2/formalization.yaml)
- [RHSmoothing.v3 Lean](../../../../IEANTN/Nodes/RHSmoothing/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHSmoothing/v3/formalization.yaml)

## Actual ordinary π−Li₂ and right-closed local counts

For L≥70, set E=e^(L/2)B(L)/L, P=4.632+0.047(1+4/(L−8))e^(L/2)/L², Q=(e^(L/2)−√(e^(L/2))B(L/2))/L. Then −E−P−R+li(2)≤π(eᴸ)−Li₂(eᴸ)≤E+P−Q+li(2), with exact v6 prime-power remainder R. Here R=min(R₀,R₁), R₀=2(log4)e^(L/2)/L+e^(L/4)/2+e^(L/3)log(L/log2), R₁=[li(e^(L/2))+e^(L/4)B(L/2)/(L/2)+P(L/2)]/2+e^(L/4)/2+e^(L/3)log(L/log2).

**Domain:** Signed v7 every realL≥70. Increments expA<p≤expB for70≤A≤B. Older symmetric v6 ray startsL≥35 and retains the old remainder below70.

**Inputs:** Unchanged Box ψ, exact compensated-J profile, and prime-power-feedback providers. Exact current source defines R=min(old remainder, lower-scale full J upper/2+e^(L/4)/2+e^(L/3)log(L/log2)); all lower-scale terms retained.

**Source:** Original RHPrimeCounting.v5/v6/v7 and SignedPiEnvelope. Not asserted to be a printed published ordinary-RH theorem.

**Verdict:** strict_gain_over_matched_complete_v6_functions_not_global_best_known. Signed upper improves the full v6 bound everywhereL≥70. Correlated interval lower allowance improves the complete symmetric two-endpoint allowance by>4. li(2) remains in each sign and cancels only in differences; J−π is actually controlled.

- [RHPrimeCounting.v5 Lean](../../../../IEANTN/Nodes/RHPrimeCounting/v5/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHPrimeCounting/v5/formalization.yaml)
- [RHPrimeCounting.v6 Lean](../../../../IEANTN/Nodes/RHPrimeCounting/v6/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHPrimeCounting/v6/formalization.yaml)
- [RHPrimeCounting.v7 Lean](../../../../IEANTN/Nodes/RHPrimeCounting/v7/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHPrimeCounting/v7/formalization.yaml)

## Actual weighted prime sum Σa<p≤b 1/p

Let r(t)=π(t)−li(t). Exactly Σa<p≤b1/p−log(logb/loga)=r(b)/b−r(a)/a+∫aᵇr(t)/t²dt. Applying the signed bounds at each sign gives strict smaller two-sided full budgets than applying the old symmetric v6 error.

**Domain:** Our theorem: every real e70≤a≤b, arbitrary interval length. Existing Lee–Nosal global Cor1.3 covers all x≥24.4 and therefore all intervals24.4≤a≤b by endpoint subtraction. Lee2026 weighted short-interval Thm1.2 separately covers x≥e20 and√xlogx≤h≤x^(3/4).

**Inputs:** Same three existing Box/compensation/feedback providers; no new numerical input or Büthe theta premise.

**Source:** Original PrimeHarmonic.lean nine accepted roots; compare Lee arXiv2403.11814v4 Theorem1.2,PDF3 with f(t)=1/t.

**Verdict:** strict_matched_old_Abel_gain_strongest_published_overlap_unresolved. New upper budget improves by≥4/a+2Q(logb)/b; lower budget improves by≥(4+2Q(loga))/a. Direct published Lee weighted bounds may be sharper on their allowed short intervals; our all-length theorem is not called a Mertens record. The published full portfolio already covers arbitrary interval lengths: Cor1.3 Eq.(5) implies |Σa<p≤b1/p−log(logb/loga)|≤(3/(8π))(logb/√b+loga/√a). Thus all-length coverage is not by itself a new range advantage. Our comparison with this complete published endpoint bound is unknown; the proved strict gain is only against the matched old v6 Abel expression.

- [Global Corollary1.3 Eq.(5)](https://arxiv.org/pdf/2312.05628v4#page=3)
- [Lee weighted short-interval Theorem1.2, f(t)=1/t](https://arxiv.org/pdf/2403.11814v4#page=3)
- [RHPrimeCounting.v7 Lean](../../../../IEANTN/Nodes/RHPrimeCounting/v7/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHPrimeCounting/v7/formalization.yaml)

## Integrated ψ primitive and actual finite-difference recovery

Under RH,x≥3: |∫₀ˣ(ψ(t)−t)dt|≤0.0462x√x+1.838x. Old v4 adds1.9851+0.5097/x. For h>0: ψ(x)−x≤h/2+[F(x+h)+F(x)]/h, F(t)=0.0462t√t+1.838t.

**Domain:** All realx≥3, every positive real h; no optimized h is silently assumed.

**Inputs:** Latest source primitive is an explicit named RH→bound input; the primitive identity and finite-difference transfer are new kernel proofs.

**Source:** Grenié–Molteni arXiv1312.4465v5, Theorem1.1,rational-field specialization,PDF3; originalv4 obsolete extra terms retained for comparison.

**Verdict:** proved_strict_source_update_and_actual_transport_gain. At everyx≥3 the primitive envelope is smaller by>1.9851. The same fixed-h actual ψ transport improves by>3.9702/h; no global PNT frontier claim follows from this small improvement alone.

- [Grenié–Molteni latest Theorem1.1,Q specialization](https://arxiv.org/pdf/1312.4465v5#page=3)
- [RHPrimeCounting.v1 Lean](../../../../IEANTN/Nodes/RHPrimeCounting/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHPrimeCounting/v1/formalization.yaml)
- [GMPrimitiveLatest.v1 Lean](../../../../IEANTN/Nodes/GMPrimitiveLatest/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/GMPrimitiveLatest/v1/formalization.yaml)

## Actual closed multiplicity N(T), both signs

Published BW Cor1.3: |N(T)−[T/(2π)log(T/(2π))−T/(2π)]|≤0.12355logT+min(0.06782loglogT+6.25796,0.97933loglogT+2.05854); also≤0.16732logT+min(0.17266loglogT+1.96334,1.61679loglogT+1.40271).

**Domain:** Every realT≥e for both BW bounds. BPT safe input usesT>2π off zero ordinates. N(T) counts0<Imρ≤T with multiplicity. Rosser/CH2 |N−main−7/8|≤0.2logT+2 holdsT≥1.

**Inputs:** All zero-count source inputs are unconditional; no RH added. Correct center shift makes upper allowances BW−7/8 and lower allowances BW+7/8. Old theorem1.1 BW branches are retained.

**Source:** Bellotti–Wong arXiv2412.15470v2 Corollary1.3,PDF3; BPT JNT238(2022),Cor1,printed743/PDF4; CH2 AppendixB LemmaB.1,PDF43.

**Verdict:** strict_gain_over_already_signed_old_portfolio_on_an_entire_band. The new exact all-branch upper minimum improves the correctly centered old signed portfolio by>1/4 for20≤logT≤25; by>0.6 versus the old symmetric three-branch portfolio there. It is not a new Riemann hypothesis assumption or a universal optimal N(T) bound.

- [BW Corollary1.3,all4branches](https://arxiv.org/pdf/2412.15470v2#page=3)
- [BPT Corollary1,printed743/PDF4](https://maths-people.anu.edu.au/~brent/pd/rpb274-final.pdf#page=4)
- [CH2 AppendixB LemmaB.1](https://arxiv.org/pdf/2512.15709v1#page=43)
- [ZeroCount.v1 Lean](../../../../IEANTN/Nodes/ZeroCount/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/ZeroCount/v1/formalization.yaml)
- [BPTOffOrdinate.v1 Lean](../../../../IEANTN/Nodes/BPTOffOrdinate/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/BPTOffOrdinate/v1/formalization.yaml)
- [BellottiWongZeroCount.v1 Lean](../../../../IEANTN/Nodes/BellottiWongZeroCount/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/BellottiWongZeroCount/v1/formalization.yaml)
- [BellottiWongZeroCount.v2 Lean](../../../../IEANTN/Nodes/BellottiWongZeroCount/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/BellottiWongZeroCount/v2/formalization.yaml)
- [ZeroCountEnvelope.v1 Lean](../../../../IEANTN/Nodes/ZeroCountEnvelope/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/ZeroCountEnvelope/v1/formalization.yaml)

## Actual multiplicity-weighted zero sums

Σa<Imρ≤b mρφ(Imρ)≤∫aᵇφ(t)log(t/(2π))/(2π)dt+φ(b)U(logb)+φ(a)V(loga)+∫aᵇ[max(0,−φ′)U(logt)+max(0,φ′)V(logt)]dt, where U,V are the exact signed zero-count minima above.

**Domain:** e≤a≤b;φ continuously differentiable, derivative continuous on the closed interval; endpoint weights nonnegative. Strict matched Rosser budget gain ifφ(b)>0 and20≤logb≤25.

**Inputs:** Same unconditional named count inputs; full finite-support/multiplicity/partial-summation proof, not an abstract user-supplied zero sequence.

**Source:** Original SignedZeroStieltjes and BellottiWongZeroCount.v2 weighted_zero/weighted_budget_gain/weighted_improves; underlying source locators as signed-zero.

**Verdict:** actual_downstream_weighted_consumer_with_a_quantified_strict_gain. New whole budget+φ(b)/4 is strictly below the same Rosser absolute-derivative budget. Exact Ioc endpoint convention and both signs are used.

- [Source count input Corollary1.3; weighted theorem is an original proved bridge](https://arxiv.org/pdf/2412.15470v2#page=3)
- [BellottiWongZeroCount.v2 Lean](../../../../IEANTN/Nodes/BellottiWongZeroCount/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/BellottiWongZeroCount/v2/formalization.yaml)
- [CMSZeroSummation.v1 Lean](../../../../IEANTN/Nodes/CMSZeroSummation/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/CMSZeroSummation/v1/formalization.yaml)

## Integer zero-count rounding beyond the signed hybrid

For A=e¹⁸,B=e²⁰,φ(t)=(20−logt)/2 and E=ΣA<Imρ≤B mρφ(Imρ)−∫Aᴮφ(t)log(t/(2π))/(2π)dt: −9.491≤E≤9.381. Both signed endpoint/integral budgets improve by at least0.449.

**Domain:** One exact fixed all-real ramp interval[e¹⁸,e²⁰]; integer-valued actual N(T), not a postulated simple-zero sequence. Separate optional finite279 consequence retains the CH2 small-range input.

**Inputs:** Only exact BPT off-ordinate and full BW Cor1.3 count contracts; formal right-limit extension handles ordinates. No RH for the ramp result and no new numerical input.

**Source:** Original timely A11 prefix0003 ZeroRound/ZeroRamp; independent actual canonical bridge and exact primary source comparison.

**Verdict:** independently_verified_new_rounding_gain_over_the_signed_baseline. Uses u−u¹⁹≤u and its mean9/20, with a proved C1 periodic antiderivative and explicit0.001 endpoint loss. No claim of global originality/optimality or overall exposure superiority.

- [Actual BW count input Corollary1.3](https://arxiv.org/pdf/2412.15470v2#page=3)
- [Actual safe off-ordinate BPT input Corollary1](https://maths-people.anu.edu.au/~brent/pd/rpb274-final.pdf#page=4)
- [BPTOffOrdinate.v1 Lean](../../../../IEANTN/Nodes/BPTOffOrdinate/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/BPTOffOrdinate/v1/formalization.yaml)
- [BellottiWongZeroCount.v2 Lean](../../../../IEANTN/Nodes/BellottiWongZeroCount/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/BellottiWongZeroCount/v2/formalization.yaml)

## Actual local prime-power correlation and strict prime windows

Exactly θ(b)−θ(a)=ψ(b)−ψ(a) on the finite prime-power plateau. Table1 alone then gives prime p∈(a,a+1.390173√a) on the tight slab, and p∈(a,a+1.391√a) on the wider slab.

**Domain:** Plateau2·10¹⁰≤a≤b≤20004990720; tight a≤20004794000; wide a≤39999721000 with common lower2·10¹⁰.

**Inputs:** Only the actual complete published Table1 input for the prime windows. Plateau arithmetic has no analytic premise. The separately refuted real θ bound is unused. No new source-first PV claim.

**Source:** Original admitted A04 SignedTheta source; Büthe Table1,printed2005/PDF15. Benchmark Ramaré–Saouter2003 Theorem3,printed13/PDF4.

**Verdict:** valid_Table1_only_transfer_but_published_prime_gap_benchmark_dominates. Published RS gives p∈(a,a+a/28313999], and throughout2·10¹⁰≤a≤4·10¹⁰, a/28313999<1413<1.390173√a. Thus both A04 prime-window claims are substantially weaker than an existing published independent computation. The correlation mechanism is the contribution.

- [Actual Table1](https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf#page=15)
- [Named Ramaré–Saouter Theorem3,printed13/PDF4; exact journal locator recovered, superseding old metadata Corollary1 note](https://doi.org/10.1016/S0022-314X(02)00029-X)
- [Buthe.v1 Lean](../../../../IEANTN/Nodes/Buthe/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Buthe/v1/formalization.yaml)
- [RamareSaouter2003.v1 Lean](../../../../IEANTN/Nodes/RamareSaouter2003/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RamareSaouter2003/v1/formalization.yaml)

## Finite-height versus full RH error contracts

Büthe finite-height: |ψ−x|≤√x(logx)²/(8π), |θ−x|≤√x(logx)²/(8π), |π−li|≤√xlogx/(8π), only within the exact height-dependent range. CH2 finite-height centered ψ bound has πx/(T−1)+C_T√x with its exact mainFactor(T).

**Domain:** Büthe ψx>59,θx>599,ordinaryπx>2657; each additionally satisfies withinRange(T,x). CH2 T≥10⁷, x>max(T,10⁹). Actual whole-ray fixed-height corollary has its separately provedx≥1 domain.

**Inputs:** Finite-height RH and the named source statements, not full ordinary RH; do not extrapolate the finite-height range or drop the main-factor correction.

**Source:** Büthe2016 Theorem2 and Eqs.(7.1),(7.2); Chirre–Helfgott Corollaries1.2/1.3.

**Verdict:** different_hypothesis_and_range_class_no_unqualified_dominance. Lee–Nosal ordinary-RH asymptotics and these fixed finite-height statements are not interchangeable premises. Exact withinRange definitions and source tables are preserved in the canonical-clause appendix.

- [Author version of Büthe2016 Theorem2/Eqs.(7.1),(7.2); named journal identity remains separately recorded](https://arxiv.org/pdf/1410.7015v4)
- [CH2 Corollaries1.2/1.3](https://arxiv.org/pdf/2512.15709v1)
- [Buthe2016.v1 Lean](../../../../IEANTN/Nodes/Buthe2016/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Buthe2016/v1/formalization.yaml)
- [CH2.v1 Lean](../../../../IEANTN/Nodes/CH2/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/CH2/v1/formalization.yaml)

## Seven-eighths zero-free PNT portfolio

QRH density example: Eψ(x)≤0.01310x^(−1/8) forx≥e³⁰⁰, with exact finite-height CH2 minimum retained. Later moment example: Eψ,Eπ≤0.008848544x^(−1/8); same-premise ordinary-kernel direct-vector control0.008732871x^(−1/8).

**Domain:** Each exact density-frontier row has its own onset. Moment bounds startx≥e³⁰⁰; future profile has every real logarithmic onsetL≥330. Eπ=|π−Li₂|/(x/logx), not PV-li relative error.

**Inputs:** QRH seven-eighths zero-freeness, retained finite-height RH/density inputs and named analytic/numerical providers. Ordinary RH is a strictly different hypothesis class. Kernel control is not source-first PV.

**Source:** Original CH2/QRHCH2/MomentPNT canonical contracts; FKS/HPY remain literal literature-backed analytic inputs.

**Verdict:** conditional_historical_portfolio_global_same_premise_frontier_unknown. Preserve all fixed rows, algorithms and assumptions; no table point is silently upgraded to an all-ray bound. No claim that these conditional results dominate ordinary-RH Lee–Nosal.

- [CH2 source; the seven-eighths/density/moment transfer is original, not printed in CH2](https://arxiv.org/pdf/2512.15709v1)
- [QRHCH2.v1 Lean](../../../../IEANTN/Nodes/QRHCH2/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/QRHCH2/v1/formalization.yaml)
- [QRHCH2.v2 Lean](../../../../IEANTN/Nodes/QRHCH2/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/QRHCH2/v2/formalization.yaml)
- [QRHCH2.v3 Lean](../../../../IEANTN/Nodes/QRHCH2/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/QRHCH2/v3/formalization.yaml)
- [QRHCH2.v4 Lean](../../../../IEANTN/Nodes/QRHCH2/v4/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/QRHCH2/v4/formalization.yaml)
- [QRHCH2.v5 Lean](../../../../IEANTN/Nodes/QRHCH2/v5/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/QRHCH2/v5/formalization.yaml)
- [QRHCH2.v6 Lean](../../../../IEANTN/Nodes/QRHCH2/v6/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/QRHCH2/v6/formalization.yaml)
- [QRHPropagation.v1 Lean](../../../../IEANTN/Nodes/QRHPropagation/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/QRHPropagation/v1/formalization.yaml)
- [QRHPropagation.v2 Lean](../../../../IEANTN/Nodes/QRHPropagation/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/QRHPropagation/v2/formalization.yaml)
- [QRHPropagation.v3 Lean](../../../../IEANTN/Nodes/QRHPropagation/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/QRHPropagation/v3/formalization.yaml)
- [MomentPNT.v1 Lean](../../../../IEANTN/Nodes/MomentPNT/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/MomentPNT/v1/formalization.yaml)

## Unconditional classical relative ψ/θ/π profiles

Classical format E(x)≤A(logx/R)^B exp(−C√(logx/R)); finite relative bounds and exact table rows retain their own constants and onsets. Theta→pi uses the full μ correction and its second onsetx₁.

**Domain:** Exact per-clause domains in the frozen canonical table; in particular Theorem3 requiresx₁≥max(x₀,exp((1+C/(2√R))²)) and C/(2√R)≤√logx₀.

**Inputs:** Unconditional zero-free/density and finite computational source inputs versus separate QRH-updated branches. No theorem is asserted merely from a canonical Prop definition.

**Source:** Original FKS/FKS2 published theorem/table locators retained in each row; independent complete source comparison remains pending for multiple inherited clauses.

**Verdict:** whole_portfolio_optimality_unknown_exact_claims_preserved. Do not compare classical, power-saving and RH envelopes by their leading coefficient alone. Evaluate complete functions on the exact common domains and equal provider classes; no global dominance certificate is supplied for these inherited rows.

- [Named FKS2 journal; unresolved inherited row locators remain pending](https://doi.org/10.1007/s40993-023-00454-w)
- [FKS.v1 Lean](../../../../IEANTN/Nodes/FKS/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS/v1/formalization.yaml)
- [FKS.v2 Lean](../../../../IEANTN/Nodes/FKS/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS/v2/formalization.yaml)
- [FKS.v3 Lean](../../../../IEANTN/Nodes/FKS/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS/v3/formalization.yaml)
- [FKS2.v1 Lean](../../../../IEANTN/Nodes/FKS2/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS2/v1/formalization.yaml)
- [FKS2.v2 Lean](../../../../IEANTN/Nodes/FKS2/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS2/v2/formalization.yaml)
- [FKS2.v3 Lean](../../../../IEANTN/Nodes/FKS2/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS2/v3/formalization.yaml)
- [FKS2.v4 Lean](../../../../IEANTN/Nodes/FKS2/v4/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS2/v4/formalization.yaml)
- [FKS2.v5 Lean](../../../../IEANTN/Nodes/FKS2/v5/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS2/v5/formalization.yaml)
- [FKS2.v6 Lean](../../../../IEANTN/Nodes/FKS2/v6/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS2/v6/formalization.yaml)
- [FKS2.v7 Lean](../../../../IEANTN/Nodes/FKS2/v7/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS2/v7/formalization.yaml)
- [FKS2.v8 Lean](../../../../IEANTN/Nodes/FKS2/v8/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS2/v8/formalization.yaml)
- [FKS2.v9 Lean](../../../../IEANTN/Nodes/FKS2/v9/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS2/v9/formalization.yaml)

## Historical false finite ν cap, latest upstream repair

Old source capν≤6.3376·10⁻⁷ is false; independently ν lies between6.33809·10⁻⁷ and6.33810·10⁻⁷. The live upstream already supplies a corrected6.3381·10⁻⁷ cap and a refutation of the old cap.

**Domain:** The fixed FKS2 ν_asymp parameter tuple atx₀=e³⁰. Larger safe cap6.339·10⁻⁷ still yields multiplier<121.0961.

**Inputs:** No retrospective primary-success change or novelty claim. Old selected statements and proofs are preserved and must not be used as accepted true inputs.

**Source:** FKS2 original Eq.(27)/Corollary14,PDF8, source-aligned wrong cap; upstream FKS2NuAsymp.v1 byRiccardoVecchi is the existing correction.

**Verdict:** known_source_side_falsehood_already_corrected_upstream. This is not a newly discovered Lean-vs-paper mismatch. Correct consumer routing is a separate obligation from possession of the corrected cap.

- [Named FKS2 paper Eq.(27)/Corollary14](https://doi.org/10.1007/s40993-023-00454-w)
- [Exact retained author PDF used for the displayed Eq.(27)/Corollary14 page8 image](https://arxiv.org/pdf/2206.12557v2#page=8)
- [FKS2Numerics.v1 Lean](../../../../IEANTN/Nodes/FKS2Numerics/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS2Numerics/v1/formalization.yaml)
- [FKS2NuAsymp.v1 Lean](../../../../IEANTN/Nodes/FKS2NuAsymp/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FKS2NuAsymp/v1/formalization.yaml)

## Fixed/epsilon/eventual local prime population

New attained population line c(α)=0.9438+1.1199α. Retained Gaussian branch cε(α)=(20582561296/24680948495)(1+2α)+ε, ε>0. The new envelope is the literal minimum with every retained old curve and analytic-family branch.

**Domain:** For each fixedα≥0 and eachpositiveε, eventualx has more thanα√x primes in its stated half-open window. No common finite onset follows from the eventual quantifier. Adaptive claims have their original nested eventual quantifiers.

**Inputs:** Same named CMS/BR/RH inputs; new fixed profile consumes the source-first C/FFT/roundoff/norm provider. Gaussian/analytic branches remain separately kernel analytical, not mislabeled PV.

**Source:** Original RHWeightedPopulation.v3, PopulationFourierNorm.v1, and exact original Gaussian/analytic derivations. Primary CMS/BR contracts remain explicit.

**Verdict:** strict_installed_portfolio_gain_on_a_proved_density_interval_not_global_optimality. The exact old-fixed/Gaussian envelope improves precisely for92738255/385757839<α<5436/1597 whenε≥0. Atα=1 the new attained coefficient is2.0637. This is different from the explicit1423-onset density coefficient2.14891875.

- [CMS functional/population source inputs; not the original new curve](https://arxiv.org/pdf/1708.04122v2)
- [BRv2 norm/strip source input; new curve is a project derivation](https://zenodo.org/records/24429650)
- [RHWeightedPopulation.v1 Lean](../../../../IEANTN/Nodes/RHWeightedPopulation/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHWeightedPopulation/v1/formalization.yaml)
- [RHWeightedPopulation.v2 Lean](../../../../IEANTN/Nodes/RHWeightedPopulation/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHWeightedPopulation/v2/formalization.yaml)
- [RHWeightedPopulation.v3 Lean](../../../../IEANTN/Nodes/RHWeightedPopulation/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHWeightedPopulation/v3/formalization.yaml)
- [RHAsymptoticGaussian.v1 Lean](../../../../IEANTN/Nodes/RHAsymptoticGaussian/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHAsymptoticGaussian/v1/formalization.yaml)
- [RHAsymptoticGaussian.v2 Lean](../../../../IEANTN/Nodes/RHAsymptoticGaussian/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHAsymptoticGaussian/v2/formalization.yaml)
- [RHAsymptoticGaussian.v3 Lean](../../../../IEANTN/Nodes/RHAsymptoticGaussian/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHAsymptoticGaussian/v3/formalization.yaml)
- [RHAsymptoticGaussian.v4 Lean](../../../../IEANTN/Nodes/RHAsymptoticGaussian/v4/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHAsymptoticGaussian/v4/formalization.yaml)
- [RHAnalyticFlatPopulation.v1 Lean](../../../../IEANTN/Nodes/RHAnalyticFlatPopulation/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHAnalyticFlatPopulation/v1/formalization.yaml)

## Finite real prime-gap and count evolution

Canonical finite branches:0.8√xlogx through e¹⁸² fromx=4;0.74 through e⁶⁷ fromx=11;0.75 through e⁷⁶ fromx=11. Supplemental independently replayed D13 gives0.8 through e¹⁹²,0.79722 through e¹⁸⁰,0.798 through e¹⁸³,0.801 through e¹⁹⁶.

**Domain:** All real intervals and strict prime endpoints as stated. D13 actual prime count>√x/(1000logx)−1 on e⁴²≤x≤e¹⁹² needs no historical finite-gap input; its whole finite prime-window conclusion retains the original small-range input.

**Inputs:** Unchanged seven analytic source inputs, BR norm identity, ordinary RH, original actual Fap source facts, and historical finite-gap provider where needed. New signed-log cap is separately source-linked; no new unverified premise.

**Source:** Original FapDilatedConsumers and source moment chain; exact controlled D13 posthoc manifest and independent provider-bound replay. Canonical v4 and supplemental D13 are not conflated.

**Verdict:** actual_finite_range_gain_with_same_inputs_global_competitor_unknown_outside_domains. This is not a global0.8 theorem. Malko and other global conditional bounds have different widths and original finite evidence. Future D18 actual-provider acceptance remains pending and is not counted as complete.

- [CMS source inputs; new finite ray lengths are original source-fact consumers](https://arxiv.org/pdf/1708.04122v2)
- [BRv2 analytic norm/strip input](https://zenodo.org/records/24429650)
- [RHFiniteAffineIntervals.v1 Lean](../../../../IEANTN/Nodes/RHFiniteAffineIntervals/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHFiniteAffineIntervals/v1/formalization.yaml)
- [RHFiniteAffineIntervals.v2 Lean](../../../../IEANTN/Nodes/RHFiniteAffineIntervals/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHFiniteAffineIntervals/v2/formalization.yaml)
- [RHFiniteAffineIntervals.v3 Lean](../../../../IEANTN/Nodes/RHFiniteAffineIntervals/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHFiniteAffineIntervals/v3/formalization.yaml)
- [RHFiniteAffineIntervals.v4 Lean](../../../../IEANTN/Nodes/RHFiniteAffineIntervals/v4/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHFiniteAffineIntervals/v4/formalization.yaml)
- [FapSignedLogMoment.v1 Lean](../../../../IEANTN/Nodes/FapSignedLogMoment/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FapSignedLogMoment/v1/formalization.yaml)
- [FapSignedLogMoment.v2 Lean](../../../../IEANTN/Nodes/FapSignedLogMoment/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/FapSignedLogMoment/v2/formalization.yaml)

## Strong external RH prime-gap comparator

Malko: for every realx≥4 there is a prime in(x,x+0.851051124384193√xlogx].

**Domain:** Fullx≥4 ray; right endpoint is closed. To infer a strict-open bound without endpoint arithmetic use any c>0.851051124384193, not equality.

**Inputs:** Published ordinary-RH result. The supplied author Lean theorem additionally exposes IntegralBounds,FiniteData and RH→ExplicitBounds as named inputs; their presence is not a completed RH-only Lean proof.

**Source:** Malko latest primary source and original supplementary Lean/Python certificate, exact source receipts and75-record independent replay under gaps.

**Verdict:** external_benchmark_with_endpoint_and_formalization_limits. The tiny0.851051124376498 numerical functional scout is not an accepted new ANT/Lean/PV theorem and is excluded from the frontier. No unqualified strict-open claim at the printed equality coefficient.

- [Malko Theorem1,source supplement main.tex label thm:prime,line38](https://zenodo.org/records/24545692)
- [RHGlobalAffineIntervals.v1 Lean](../../../../IEANTN/Nodes/RHGlobalAffineIntervals/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHGlobalAffineIntervals/v1/formalization.yaml)
- [RHOnePrimeEvolution.v1 Lean](../../../../IEANTN/Nodes/RHOnePrimeEvolution/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/RHOnePrimeEvolution/v1/formalization.yaml)

## Prime powers, primorial/LCM, weighted arithmetic and Goldbach

Exact complete per-clause formulas are enumerated in OWNER_PNT_FRONTIER.csv/JSON, including actual (n,n+1) power endpoints, strict counts, nth-prime indexing, log(lcm≤n)=ψ(n), and log(primorial≤n)=θ(n) where used.

**Domain:** No shared onset is invented across these heterogeneous consumers. Natural versus real parameters, finite seams, whole-ray bounds and eventual clauses remain explicit in the literal formulas.

**Inputs:** Each row preserves all exact declared providers. Inherited MobiusRH power_bound explicitly remains an unresolved analytic proposal; its conditional weighted consumer is not a completed RH→Möbius theorem.

**Source:** Each actual current Conclusions declaration, full module definitions and canonical metadata source record is pinned; multiple original-source reviews and whole-portfolio comparisons are explicitly pending.

**Verdict:** enumerated_actual_consumers_with_unknown_complete_Pareto_frontier. An earlier-onset or lower-coefficient result is not called uniformly best without its complete comparison. In particular cube/population routes inheriting the false all-real Büthe upper input need their own integer/slack repair before unconditional evidence acceptance; the new population/index v2 repair is not silently assumed to rewrite every old caller.

- [PrimePowerPopulation.v1 Lean](../../../../IEANTN/Nodes/PrimePowerPopulation/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/PrimePowerPopulation/v1/formalization.yaml)
- [PrimePowerPopulation.v2 Lean](../../../../IEANTN/Nodes/PrimePowerPopulation/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/PrimePowerPopulation/v2/formalization.yaml)
- [ThetaCubePopulation.v1 Lean](../../../../IEANTN/Nodes/ThetaCubePopulation/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/ThetaCubePopulation/v1/formalization.yaml)
- [ThetaCubePopulation.v2 Lean](../../../../IEANTN/Nodes/ThetaCubePopulation/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/ThetaCubePopulation/v2/formalization.yaml)
- [ThetaCubePopulation.v3 Lean](../../../../IEANTN/Nodes/ThetaCubePopulation/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/ThetaCubePopulation/v3/formalization.yaml)
- [PrimeQuantile.v1 Lean](../../../../IEANTN/Nodes/PrimeQuantile/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/PrimeQuantile/v1/formalization.yaml)
- [PrimeQuantile.v2 Lean](../../../../IEANTN/Nodes/PrimeQuantile/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/PrimeQuantile/v2/formalization.yaml)
- [PrimeQuantile.v3 Lean](../../../../IEANTN/Nodes/PrimeQuantile/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/PrimeQuantile/v3/formalization.yaml)
- [PrimeQuantile.v4 Lean](../../../../IEANTN/Nodes/PrimeQuantile/v4/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/PrimeQuantile/v4/formalization.yaml)
- [Primorial.v1 Lean](../../../../IEANTN/Nodes/Primorial/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Primorial/v1/formalization.yaml)
- [Primorial.v2 Lean](../../../../IEANTN/Nodes/Primorial/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Primorial/v2/formalization.yaml)
- [Primorial.v3 Lean](../../../../IEANTN/Nodes/Primorial/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Primorial/v3/formalization.yaml)
- [Primorial.v4 Lean](../../../../IEANTN/Nodes/Primorial/v4/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Primorial/v4/formalization.yaml)
- [Lcm.v1 Lean](../../../../IEANTN/Nodes/Lcm/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Lcm/v1/formalization.yaml)
- [Lcm.v2 Lean](../../../../IEANTN/Nodes/Lcm/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Lcm/v2/formalization.yaml)
- [Lcm.v3 Lean](../../../../IEANTN/Nodes/Lcm/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Lcm/v3/formalization.yaml)
- [Lcm.v4 Lean](../../../../IEANTN/Nodes/Lcm/v4/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Lcm/v4/formalization.yaml)
- [Lcm.v5 Lean](../../../../IEANTN/Nodes/Lcm/v5/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Lcm/v5/formalization.yaml)
- [Lcm.v6 Lean](../../../../IEANTN/Nodes/Lcm/v6/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Lcm/v6/formalization.yaml)
- [Goldbach.v1 Lean](../../../../IEANTN/Nodes/Goldbach/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Goldbach/v1/formalization.yaml)
- [Goldbach.v2 Lean](../../../../IEANTN/Nodes/Goldbach/v2/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Goldbach/v2/formalization.yaml)
- [Goldbach.v3 Lean](../../../../IEANTN/Nodes/Goldbach/v3/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/Goldbach/v3/formalization.yaml)
- [MertensRH.v1 Lean](../../../../IEANTN/Nodes/MertensRH/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/MertensRH/v1/formalization.yaml)
- [MobiusRH.v1 Lean](../../../../IEANTN/Nodes/MobiusRH/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/MobiusRH/v1/formalization.yaml)

## Published full-ray first and reciprocal Mertens sums

Under ordinary RH: |Σp≤x(logp)/p−logx−E|≤3(logx)²/(8π√x),x≥43.1; |Σp≤x1/p−loglogx−B|≤3logx/(8π√x),x≥24.4. Here E is the log-weighted Mertens constant and B is the reciprocal-prime Mertens constant.

**Domain:** All real x≥43.1 or24.4 respectively; after endpoint subtraction every24.4≤a≤b.

**Inputs:** Ordinary RH and the literal published Cor1.3; no Box, QRH, native computation or numerical anchor is needed for this comparator. The publication is a named source input, not a newly proved Lean theorem here.

**Source:** Lee–Nosal arXiv2312.05628v4,Corollary1.3 Eqs.(4),(5),PDF3. Constants introduced onPDF1.

**Verdict:** Missing published comparator recovered; comparison with new conditional Box harmonic expression remains unknown.. For R(x)=Σp≤x1/p−loglogx−B, exactly D(a,b)=R(b)−R(a) because a<p≤b. Hence |D(a,b)|≤|R(b)|+|R(a)|≤(3/(8π))(logb/√b+loga/√a). B cancels. This full-domain source is distinct from the more specialized weighted short-interval theorem.

- [Corollary1.3,Eqs.(4),(5),PDF3](https://arxiv.org/pdf/2312.05628v4#page=3)
- [MertensRH.v1 Lean](../../../../IEANTN/Nodes/MertensRH/v1/Conclusions.lean) · [canonical Blueprint metadata](../../../../IEANTN/Nodes/MertensRH/v1/formalization.yaml)
