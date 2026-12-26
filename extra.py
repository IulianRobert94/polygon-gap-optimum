"""Exact certificates for the extra polynomial obstructions over F_1033.

Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
OpenAI Codex assisted as a research and implementation tool.
See Proof.md for the characteristic-zero argument.
"""

from itertools import combinations
from math import comb

P = 1033


# Polynomials are lists in ascending order. Every coefficient lies in F_P.
def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def muladd(out, a, b, scalar):
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] = (out[i+j] + scalar*x*y) % P


def scale(f, c):
    return [c*x % P for x in f]


def remainder(f, g):
    f = f[:]
    inv = pow(g[-1], -1, P)
    while len(f) >= len(g):
        c = f[-1]*inv % P
        k = len(f)-len(g)
        for j, x in enumerate(g):
            f[k+j] = (f[k+j]-c*x) % P
        trim(f)
    return f


def coprime(f, g):
    while g:
        f, g = g, remainder(f, g)
    return len(f) == 1


def resultant(f, g):
    """Euclidean recursion in the variable z."""
    a = 1
    while g:
        n, m = len(f)-1, len(g)-1
        if n < 0:
            return 0
        if m == 0:
            return a*pow(g[0], n, P) % P
        h = remainder(f, g)
        if not h:
            return 0
        a = a * (-1 if n*m % 2 else 1) * pow(g[-1], n+1-len(h), P) % P
        f, g = g, h
    return 0


def interpolate(values):
    """Newton forward differences at consecutive integers starting at 0."""
    out = [0]*len(values)
    basis = [1]
    inv_fact = 1
    for i in range(len(values)):
        if i:
            inv_fact = inv_fact * pow(i, -1, P) % P
        muladd(out, basis, [values[0]], inv_fact)
        new = [0]*(len(basis)+1)
        muladd(new, basis, [-i, 1], 1)
        basis = new
        values = [(y-x) % P for x, y in zip(values, values[1:])]
    return trim(out)


def reflected(f):
    """The coefficients of f(1-w)."""
    return trim([(-1)**j*sum(comb(i, j)*f[i] for i in range(j, len(f))) % P
                 for j in range(len(f))])


def marked_factor(v):
    """Polynomial with the eleven marked simple roots over zero at D=44."""
    f, t = [0, 1], [2, 1]
    for j in range(2, 13):
        f.append((f[-1]+v*f[-2]) % P)
        t.append((t[-1]+v*t[-2]) % P)
    return [1] + [(comb(12, j)*(t if j % 2 else f)[12-j] *
                   pow(1+4*v, j//2, P)*pow(f[12], j-1, P)) % P
                  for j in range(1, 12)]


def extras(b, w):
    """The three cases with one unmarked simple point z.

    b=0 has z over zero. For b=1,2 it lies over one and b counts all
    simple points over one. For b<2, w=None gives G=X^12-1. For b=2
    the argument w is the invariant v in the note, and the marked
    simple point over one is fixed at X=0.
    """
    if b == 2:
        F = [[x] for x in marked_factor(w)]
    else:
        if w is None:
            G = [[1]] + [[0]]*11 + [[P-1]]
        else:
            G = [[1]] + [[comb(12, j)*w % P] for j in range(1, 13)]
        F = G if b == 1 else [[1]] + [
            [G[j][0] if j <= 12 else 0, -G[j-1][0] % P] for j in range(1, 14)]
    D, n = 46-b, 11
    ell, q, E = [[1]], [[D]], {}
    for j in range(1, 15):
        a = [0]*(j+1)
        for i in range(max(0, j+1-len(F)), min(n, j-1)+1):
            muladd(a, ell[i], F[j-i], D-j-2*i)
        t = scale(a, D-2*j)
        if b:
            muladd(t, [0, 1], q[j-1], -(D-2*j+1))
        for i in range(max(1, j-n), min(n, j-1)+1):
            muladd(t, ell[i], ell[j-i], -D*D)
        if j <= n:
            ell.append(scale(t, -pow((j-D)*(6*j+D), -1, P)))
            muladd(a, ell[j], [1], D-3*j)
        else:
            E[j] = trim(t)
        q.append(a)
    assert all(len(E[j]) == j+1 for j in (12, 13, 14))
    return E[12], E[13], E[14]


def check_extra(b):
    deg = 12*14
    R = interpolate([resultant(u, v) for u, _, v in
                     (extras(b, w) for w in range(deg+1))])
    assert len(R) == deg+1
    assert R[:14] == [0]*14 and R[14] != 0
    H = R[14:]
    rev = reflected(H)
    assert len(H) == len(rev) == 155
    assert coprime(H, rev)
    u, _, v = extras(b, None)
    at_infinity = resultant(u, v)
    assert at_infinity != 0
    print(f"D={46-b}, deg R={len(R)-1}, [w^168]R={R[-1]}, [w^14]R={R[14]}")
    print(f"  gcd(H(w),H(1-w))=1, resultant at the axial pole={at_infinity}")


def check_mixed_extra():
    # Compare the invariant formula with the homogeneous binomial expansion.
    for w in range(P):
        s = pow(w+1, 12, P)-pow(w, 12, P)
        g = [1] + [comb(12, j)*(pow(w+1, 12-j, P)-pow(w, 12-j, P)) *
                   pow(s, j-1, P) % P for j in range(1, 12)]
        assert marked_factor(w*(w+1) % P) == g
    print(f"D=44, binomial formula checked at all {P} residues")
    values = [extras(2, v) for v in range(841)]
    A = interpolate([resultant(f, g) for f, g, _ in values])
    B = interpolate([resultant(f, g) for f, _, g in values])
    assert len(A) == 781 and len(B) == 841
    assert coprime(A, B)
    print(f"D=44, degrees 780 and 840, leading coefficients {A[-1]} and {B[-1]}, gcd=1")


def vertex(w, root):
    """The polynomial (root-1)*f_12(w)/(1-w*(root-1)) evaluated at w."""
    a = 1-w*(root-1)
    if a % P:
        return (root-1)*(pow(w+1, 12, P)-pow(w, 12, P))*pow(a, -1, P) % P
    return -12*(pow(w+1, 11, P)-pow(w, 11, P)) % P


def monic(roots):
    coeffs = [1]
    for v in roots:
        new = [0]*(len(coeffs)+1)
        muladd(new, coeffs, [1, -v], 1)
        coeffs = new
    return coeffs


def mixed(D, F, S):
    """F and S contain selected roots over zero and one in descending order."""
    ell, q, E = [1], [D], []
    n = 10
    for j in range(1, 13):
        a = sum((D-j-2*i)*ell[i]*F[j-i] for i in range(max(0, j+1-len(F)), min(n, j-1)+1))
        t = (D-2*j)*a + sum((D-2*j+i)*S[i]*q[j-i] for i in range(1, min(j, len(S)-1)+1))
        t -= D*D*sum(ell[i]*ell[j-i] for i in range(max(1, j-n), min(n, j-1)+1))
        if j <= n:
            x = -t*pow((j-D)*(6*j+D), -1, P) % P
            ell.append(x)
            a += (D-3*j)*x
        else:
            E.append(t % P)
        q.append(a % P)
    return E


def check_mixed():
    root = 14
    assert pow(root, 12, P) == 1 and pow(root, 6, P) != 1 and pow(root, 4, P) != 1
    points = [[vertex(w, pow(root, i, P)) for i in range(12)] for w in range(121)]
    for w, roots in enumerate(points):
        assert roots[0] == 0
        assert monic(roots[1:]) == marked_factor(w*(w+1) % P)
    totals = []
    for h in range(1, 13):
        count = 0
        for B in combinations(range(12), h):
            best = min(tuple(sorted((s*j+c) % 12 for j in B))
                       for s in (-1, 1) for c in range(12))
            if best != B:
                continue
            assert B[0] == 0
            count += 1
            es = [mixed(42-h, monic(r for i, r in enumerate(V) if i not in B),
                        monic(V[i] for i in B)) for V in points]
            a = interpolate([u for u, _ in es])
            b = interpolate([v for _, v in es])
            assert len(a) == 111 and len(b) == 121
            assert coprime(a, b)
        totals.append(count)
    assert totals == [1, 6, 12, 29, 38, 50, 38, 29, 12, 6, 1, 1]
    print(f"{sum(totals)} nonempty sets over one modulo dihedral symmetry")
    print(f"  classes by size {totals}, all residual gcds equal 1")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are enabled.")
    assert all(P % i for i in range(2, 33)) and 33*33 > P
    print(f"Prime modulus {P}")
    for b in (0, 1):
        check_extra(b)
    check_mixed_extra()
    check_mixed()
