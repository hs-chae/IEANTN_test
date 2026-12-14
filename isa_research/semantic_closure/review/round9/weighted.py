"""Find the least trial-pair cost of an ordered prime cover of the fixed interval."""
from bisect import bisect_right
from collections import deque
from math import isqrt

LO = 3273
HI = 89693
# No witness at x < HI can reach the integer upper endpoint below.
LIMIT = (126 * HI - 1) // 125


def weighted_cover():
    sieve = bytearray([1]) * (LIMIT + 1)
    sieve[:2] = bytes(2)
    for i in range(2, isqrt(LIMIT) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytes(len(sieve[i * i :: i]))
    primes = [i for i, prime in enumerate(sieve) if prime]
    cost = {LO: (0, 0)}
    predecessor = {}
    eligible = deque([LO])
    for prime in primes:
        if prime <= LO:
            continue
        # A cover can next select p exactly when 125*p < 126*previous.
        while eligible and 126 * eligible[0] <= 125 * prime:
            eligible.popleft()
        if not eligible:
            break
        previous = eligible[0]
        weight = bisect_right(primes, isqrt(prime))
        cost[prime] = (cost[previous][0] + weight, cost[previous][1] + 1)
        predecessor[prime] = previous
        # A later predecessor expires later. It dominates at equal or smaller cost.
        while eligible and cost[prime] <= cost[eligible[-1]]:
            eligible.pop()
        eligible.append(prime)
    final = min((p for p in cost if p >= HI), key=cost.__getitem__)
    chain = []
    at = final
    while at in predecessor:
        chain.append(at)
        at = predecessor[at]
    # The backward greedy cover also attains this cost and admits a disjoint-window
    # lower bound. 90410 puts the final dual real point strictly below HI.
    backwards = []
    following = LIMIT
    while 125 * following >= 126 * LO:
        following = primes[bisect_right(primes, 125 * following // 126)]
        backwards.append(following)
    result = list(reversed(backwards))
    assert (sum(bisect_right(primes, isqrt(p)) for p in result), len(result)) == cost[final]
    return cost[final], result


if __name__ == "__main__":
    cost, chain = weighted_cover()
    print(cost)
    print(chain)
