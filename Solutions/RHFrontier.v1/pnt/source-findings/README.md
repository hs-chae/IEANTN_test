# General Buthe Lemma 3: endpoint obstruction and native counterexample

This optional audit package **does not change the frozen 2,393-module frontier
build, original network statements or original experimental outcomes**.
It separates a formal algebraic proof from a native numerical diagnosis.

The actual contract is `Buthe.v2.lemma_3_bounds`, in
`IEANTN/Nodes/Buthe/v2/Conclusions.lean`; its node documentation is
`IEANTN/Nodes/Buthe/v2/formalization.yaml`. There is no separate standalone
Blueprint label for this audit lemma. The named primary source is Jan Buthe,
*An analytic method for bounding psi(x)*, Math. Comp. 87 (2018), Lemma 3,
printed page 2007/PDF page 17. The source formula and Lean statement both use
A(a) = pi(a) - li(a) + (a-theta(a))/log(a), with **+A(a)** in the displayed
upper and lower estimates. The logarithmic integral is the un-offset principal
value. The partial-summation identity is equation (6.17), PDF page 18.
The primary PDF SHA-256 is
`1f9550ddc62fd86507d532836513b653b50f438acc554e0f27197ad269c4c189`.

## What Lean proves

`Lemma3EndpointObstruction.lean` proves these exact declarations:

- `RHFrontier.ButheEndpoint.endpoint_identity`;
- `RHFrontier.ButheEndpoint.necessary_endpoint_band`;
- `RHFrontier.ButheEndpoint.refutes_of_endpoint_margin`.

At the inclusive endpoint x=a, normalization gives
(li(a)-pi(a))/(sqrt(a)/log(a)) = (a-theta(a))/sqrt(a)-A(a)log(a)/sqrt(a).
Consequently the actual stated Lemma 3 would require both

    -2 A(a) log(a)/sqrt(a) <= (2 C/log(a))(1+5/log(a)),
    (2 c/log(a))(1+5/log(a)) <= -2 A(a) log(a)/sqrt(a).

The final theorem negates the actual general Lemma 3 **if** a true whole-interval
theta band and a strict endpoint violation are supplied. These hypotheses are
not new axioms and are not discharged by the formal algebraic proof. Four
application modules, including all three core dependencies, were independently
compiled fresh; the three theorem closures have only the standard Lean axioms.
No numerical assertion about the million-prime calculation is proved in Lean.

## What the native computations establish

Both programs use a=x=10,000,000, b=10,000,001, c=0, C=2. One uses a full exact
Eratosthenes sieve and Arb at 256 bits; the other uses odd segmented sieving,
trial-division base primes and Arb at 512 bits with Ei(log(a)). Both regenerate
664,579 primes and agree on the hash of the complete prime indicator. They
establish a directed normalized upper-bound violation greater than 0.0858.

The whole-interval theta hypothesis follows from the checked endpoints: the
only possible new integer is b=11*909091, so theta is constant, and
(t-theta(a))/sqrt(t) increases on this interval. The paper's domain permits x=a.
This is a counterexample to the printed **general Lemma 3 under the stated
native interval trust**, not a Lean numerical theorem, source-first PV, or a
refutation of the final published numerical pi bound. The two implementations
share Arb; the independent checker knew the candidate/result, and is not blinded.
No numerical output from this package is promoted into the verified network.

Original numerical source bytes are retained in `*.py.source`. The root script
is copied unchanged into its fresh output directory. The independently written
script has only its historical absolute output destination adapted to a required
argument; its original bytes and both identities are preserved. The numeric
parameters and algorithms are unchanged. Prime lists and arrays are temporary
memory and are not permanently stored.

## Reproduction

Use the research checkout, Linux, the pinned Lean compiler and generic context
from `../../pv/REPRODUCING_SOURCE_FIRST.md`. Install `requirements-native.txt` in
a private Python environment. Admit a 64 GiB/noSwap owned cgroup for the small
formal replay; preserve the project-wide scratch guard and host resources.

```sh
PYTHON=/absolute/path/to/native-venv/bin/python
REPO=/absolute/path/to/research-checkout
CONTEXT=/absolute/path/to/validated-generic-context.json
OUT=/absolute/path/to/fresh-owned-output
"$PYTHON" -B "$REPO/Solutions/RHFrontier.v1/pnt/source-findings/reproduce.py" \
  --repository "$REPO" --context "$CONTEXT" --out "$OUT" --mode all
```

Modes `lean` and `native` run the two distinct verification levels separately.
Mode `preflight` validates inputs and explicitly claims no proof acceptance.
Every completed mode writes a fresh atomic receipt; malformed JSON, changed
source pins, reused output directories and unaccepted axioms are rejected using
explicit errors, including under Python `-O` and `-OO`.

Compiler, generic Lean infrastructure and the ordinary kernel trust remain for
the formal theorem. Python, python-flint/Arb, OS and hardware are additional
trust assumptions for the numerical diagnosis. Neither program has C-source
semantics or source-first PV in this package.
