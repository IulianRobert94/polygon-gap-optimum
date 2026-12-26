"""An independent rational check of the finite gain inequalities.

Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
OpenAI Codex assisted as a research and implementation tool.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd

from extra import check_extra, check_mixed_extra, check_mixed, P

SPLIT = {4, 6, 8, 10, 14, 18, 22}
A, B = Q(2, 3), Q(1, 2)


def phi(r):
    return sum(gcd(k, r) == 1 for k in range(r))


def charge(r):
    """exp(4 gamma) for the two halves of the regular polygon."""
    m = 2**phi(r)
    p = next(k for k in range(2, r+1) if r % k == 0)  # small polygon size
    if r % 2:
        s = r
        while s % p == 0:
            s //= p
        d = p if s == 1 else 1
        return Q(m, d), Q(m, d)
    s = r//2
    p = next(k for k in range(2, s+1) if s % k == 0)
    while s % p == 0:
        s //= p
    if s > 1:
        return Q(m), Q(m)
    if p == 2:
        return Q(m, 4), Q(m)
    return Q(m, p), Q(m*p)


def uniform():
    count = 0
    for r in range(3, 250):
        if r in SPLIT or r == 12:
            continue
        x = 1+Q(3*r-7, 32)
        m = Q(r*r, 4*(r-1))
        if 3*x < r:
            c, d = Q(r, 3), Q(2*r, 3)
            m *= c**2/(x*(2*c-x)) * d**2/((c+x)*(r-x))
            if 6*x < r:
                m *= (2*c-x)*(c+x)/Q(r*r, 4)
        assert m**2 < charge(r)[0]
        count += 1
    print(f"Uniform comparisons for {count} sizes below 250")


def grid_value(r, d, e, k):
    """Compute exp(64/g times the integral of max(0,F1,F2)).

    This partitions at every crossing of two affine graphs, independently of
    the positive-part decomposition used by the Lean table.
    """
    t, g = Q(k, 16), r//2
    tau = (Q(1) if d == e else Q(17, 16)) if r == 12 else (6*g*(d+e)-7)/32

    def rows(u):
        a = g*(min(u, 2-u)+min(t*u, 2-t*u))/2-1
        b = g*(min(u, d, 2-u)+min(t*u, e, 2-t*u))-2-tau
        return Q(0), a, b

    points = {Q(0), Q(3), d, Q(1), 2-d}
    if t:
        points.update(x/t for x in (e, Q(1), 2-e) if x/t < 3)
    pts = sorted(points)
    out = Q(1)
    for x, y in zip(pts, pts[1:]):
        left, right = rows(x), rows(y)
        extra = {x, y}
        for i, j in combinations(range(3), 2):
            a, b = left[i]-left[j], right[i]-right[j]
            if a*b < 0:
                extra.add((a*y-b*x)/(a-b))
        sub = sorted(extra)
        for u, v in zip(sub, sub[1:]):
            slope = (max(rows(v))-max(rows(u)))/(v-u)
            power = 64*slope/g
            assert power.denominator == 1
            if u:
                out *= (v/u)**int(power)
            else:
                assert power == 0
    return out


def grid():
    count = 0
    for r in sorted(SPLIT | {12}):
        low, high = charge(r)
        for d, e in product((A, B), repeat=2):
            if r == 12 and d == e == A:
                continue
            for k in range(17):
                score = grid_value(r, d, e, k)
                for i in {k-1, k} & set(range(16)):
                    n = sum(3*Q(i+1, 16) > u for u in (e, 1, 2-e))
                    factor = Q(i+1, i)**n if n else 1
                    assert score*factor <= low**16*high**k
                count += 1
    assert count == 527
    print(f"Two-rate comparisons at {count} nodes")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are enabled.")
    uniform()
    grid()
    assert all(P % i for i in range(2, 33)) and 33*33 > P
    print(f"Prime modulus {P}")
    for b in (0, 1):
        check_extra(b)
    check_mixed_extra()
    check_mixed()
