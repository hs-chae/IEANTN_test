# Evidence and scope

* Input: the problem's strict bracket 112,129 on the closed log range
  [4096,infinity) is used directly. No independent validation of its
  derivation from Fiori–Kadiri–Swidinsky is claimed or needed.
* Consulted /papers/catalogue.json and /papers/Johnston2109.02249v2.txt,
  p. 1, (1.1) and preceding sentence (also notation p. 2 and
  bibliography [Sch76]). The external fact used is Schoenfeld's RH
  corollary quoted there, **not** Johnston's finite verification.
  The original Schoenfeld paper was not inspected. A unit of slack
  covers the half-weight convention. RH is used only to derive the
  polynomial prime bracket in the second part of Proof.md.
* Contributions here: a factored endpoint test with asymmetric errors,
  polynomial centre bounds and matching worst-case construction;
  unconditional numerical stability; under RH, close two-sided bounds
  for the actual infimum and two budget thresholds, and a sharp
  two-term extension to the larger inverse-fifth-power scale.
  No priority claim.
* Objections and repairs: a negative bracket test does not refute a
  prime inequality; reverse the centre bounds at the endpoint for
  actual counterexamples. A constant-width centre bracket loses the
  sign at the critical fifth-power tolerance; retaining the first
  varying coefficient resolves it. The endpoint principle is only
  sufficient under its derivative hypothesis, and is not used for
  variable budgets. No assertion that the prime infimum occurs at
  the endpoint or that the RH precision holds unconditionally.

## Reproduction
From /work run (no build or packages required):

    /usr/bin/python3 checks.py

Run successfully with assertions enabled; stdout saved in results.txt.
Ordinary computational trust, not formal program verification.
Integers and Fraction denote exact integers and rationals;
strings in comparisons denote exact terminating decimals. M checks
the factored formula against direct substitution on every call.
The derivative test uses Z times the chain derivative, i.e. w times
the derivative at w divided by 1-Z. Floor division finds the lower
decimal grid point. Integer bisection proposes adjacent grid points
for budgets; correctness does not depend on search accuracy since
the two final strict inequalities are asserted directly. The printed
grid points supply the enclosures in Proof.md. The final silent test
checks the cleared polynomial identity: its degree is at most 14,
so 15 distinct rational arguments suffice by the polynomial root bound.
Analytic inequalities and implications are proved on paper.
