# Restricted source-state update: .712121 and the complete theta block

The actual unchanged D30 C initialization and all120 source-execution blocks
supply intermediate `(lowerLogSum, primePowerCount)` words. A new Lean-kernel
postcondition on those words proves

|psi(t)-t| <= .712121 sqrt(t), for every real2000 <= t <12001.

The C checker and its printed.8032351 coefficient are unchanged. This is not a
new physical C checker, a full.712121 band below2000, or a native-assisted result.
The actual source-state provider is
`RHFrontier.D30.SourceState.psi_0712121` in `D30RestrictedSourceConsumer`.
Its source initialization/data-flow audit and portable cold supplement belong to
the separate source-state provider package.

## Actual mathematical consumption

`D30StateTheta.lean` reuses the existing restricted `CubeLowerBand` interface.
For every real10^10 <= x <=12000^3 its cube child is in[2000,12000]. The complete
first block retains

M_c(x) = x^(1/2)+x^(1/3)-.81x^(1/4)-c x^(1/6)
         +x^(1/7)-.94x^(1/14)+theta(x^(1/5))-theta(x^(1/6)).

The new actual correction is M_.712121 <=psi-theta. Its actual theta consumer is
M_.712121-.94sqrt(x) <=x-theta(x). The actual Table1 row20 instead yields
-.75sqrt(x)+M_.712121 <=x-theta(x) on2e10 <=x <=4e10.

Exact complete-block gains are .097879*x^(1/6) over.81,
.0911141*x^(1/6) over the earlier actual-C.8032351 provider, and
.087879*x^(1/6) over the kernel-only punctured.8 cube-child provider. All old
seventh-root and theta-difference terms remain on both sides.

`CanonicalD30State.lean` supplies the source node and consumes its restricted
predicate as an actual proof argument in five numerical/analytic consumers.
The canonical source output is not silently replaced with a full-band schema.
External Buthe Eq6.2, Theorem2 psi.94 and the Table1 row remain explicit arguments
with their source domains. No false all-real theta1.95 or unproved integer-theta
input is used. The exact-gain clauses are pure kernel algebra.

## Verification and release status

Two proposed node versions contain nine literal conclusions. The three canonical
definition modules were freshly compiled using only the pinned generic bootstrap.
The mathematical adapter and canonical wrappers each passed nine exact
standard-axiom root audits. Canonical proof-value checks verify all15 restricted
source/band/main arguments, the Table1 argument and the actual initialized-state
provider edge. There are no new axioms, sorry or native execution axioms.

These are separately compiled additive modules against explicitly source-associated
CURRENT-STUDY objects. This is not described as a fresh replay of their entire
import cone. The provider's separate39-source cold replay and final release
challenge/Solution/Comparator gates must be reported from their actual receipts.
No official Comparator approval is fabricated by this proposal.

## Trust boundaries

The selected source model covers the actual scalar-C fragment and supported
fixed input range. Generic pinned Lean libraries and the Lean kernel, compiler,
C runtime/unsigned-decimal printf, OS/API and hardware remain trusted. This
package adds no whole-ISO-C adequacy theorem or verified compiler. External
analytic source contracts are visible hypotheses; this is not an RH-only
claim, a strongest-published assertion or an optimality proof.
