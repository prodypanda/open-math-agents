"""Certified lower bound for the growth constant of fixed polyhexes.

Output (last line): {"interval": ["4.94092709481", "5.9047"]}

The lower endpoint is produced and checked here in exact integer arithmetic.
The upper endpoint 5.9047 is the published (Voege-Guttmann 2003) bound, the
allowed other end for a one-sided certified contribution.  Only the lower
bound is a new computation.

Input: the published fixed-polyhex counts H(1..46) (Guttmann 2009; OEIS
A001207), explicitly permitted as run.py input by the problem contract.
No other input is used; there is no network access, randomness, or
floating-point arithmetic.
"""
import json
import sys
from collections import defaultdict


# Published counts of fixed polyhexes with n cells, n = 1..46 (OEIS A001207,
# table in Guttmann 2009).  Runs of five integers per line are only layout.
H = [0,
     1, 3, 11, 44, 186,
     814, 3652, 16689, 77359, 362671,
     1716033, 8182213, 39267086, 189492795, 918837374,
     4474080844, 21866153748, 107217298977, 527266673134, 2599804551168,
     12849503756579, 63646233127758, 315876691291677, 1570540515980274,
     7821755377244303, 39014584984477092, 194880246951838595, 974725768600891269,
     4881251640514912341, 24472502362094874818, 122826412768568196148,
     617080993446201431307, 3103152024451536273288, 15618892303340118758816,
     78679501136505611375745, 396658618080234793950206, 2001232317628022658203349,
     10103836183314489605735070, 51046672861235124190631667, 258063337786459258279344114,
     1305417245856690662912152269, 6607298985024639624903163419,
     33460963467529713458350419245, 169543788582768431534598929547,
     859496482176765849253640160036, 4359288232974777294574313228655]

M = 46
assert len(H) == M + 1

# Output convention:
#   lo = "4.94092709481"  (stored and certified below as the integer pair
#                          p / q = 494092709481 / 100000000000)
#   hi = "5.9047"         (published upper bound, Voege-Guttmann 2003)
LO_STR = "4.94092709481"
HI_STR = "5.9047"
LO_P = 494092709481
LO_Q = 100000000000
# One step above the lower endpoint, used only as a negative sanity test.
NEG_STR = "4.9409270949"
NEG_P = 49409270949
NEG_Q = 10000000000

# Extension order of the inductive lower bound (sizes above M).  The value
# is deterministic; the certificate inequality below is checked exactly.
N = 400


# ---------------------------------------------------------------------------
# Exact integer certificate test
# ---------------------------------------------------------------------------
# For nonnegative d_1..d_N and C = p/q > 0,
#
#     T(1/C) > 1/2   <=>   2 * sum_{k=1}^N d_k * (q/p)^k > 1
#                    <=>   2 * sum_{k=1}^N d_k * q^k * p^(N-k) > p^N.
#
# The right side is evaluated with integers only (no rounding).
def cert_holds(d, N, p, q):
    """Return True iff 2 * sum_{k=1}^N d[k] * (q/p)^k > 1, exactly."""
    s = d[N]              # Horner form of sum_{k=1}^N d[k] * q^k * p^(N-k)
    ppow = 1
    for k in range(N - 1, 0, -1):
        ppow *= p
        s = s * q + d[k] * ppow
    num = s * q           # = sum_{k=1}^N d[k] * q^k * p^(N-k)
    return 2 * num > p ** N


# ---------------------------------------------------------------------------
# Brute-force self-test for n <= 8 (stdlib only, about one second).
# ---------------------------------------------------------------------------
# Axial coordinates for the triangular lattice: allowed steps are
# +-(1,0), +-(0,1), +-(1,-1).  Two columns L (y-set) and R (y-set) on
# successive x-coordinates form a seam when min R == max L (type 1) or
# max R == min L - 1 (type 2).  In either case the unique crossing edge is a
# bridge, so a polyhex with no seam is a "two-seam-free" animal (D2).
NB = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def _normalize(cells):
    mx = min(x for x, y in cells)
    my = min(y for x, y in cells)
    return frozenset((x - mx, y - my) for x, y in cells)


def _seam_count(cells):
    cols = defaultdict(set)
    for x, y in cells:
        cols[x].add(y)
    xs = sorted(cols)
    count = 0
    for x, x2 in zip(xs, xs[1:]):
        L, R = cols[x], cols[x2]
        if min(R) == max(L) or max(R) == min(L) - 1:
            count += 1
    return count


def self_test():
    nmax = 8
    animals = [set() for _ in range(nmax + 1)]
    animals[1] = {frozenset([(0, 0)])}
    for n in range(1, nmax):
        nxt = set()
        for a in animals[n]:
            for x, y in a:
                for dx, dy in NB:
                    p = (x + dx, y + dy)
                    if p not in a:
                        nxt.add(_normalize(a | {p}))
        animals[n + 1] = nxt
    exact = [0] * (nmax + 1)
    seam_free = [0] * (nmax + 1)
    for n in range(1, nmax + 1):
        exact[n] = len(animals[n])
        seam_free[n] = sum(1 for a in animals[n] if _seam_count(a) == 0)
    for n in range(1, nmax + 1):
        assert exact[n] == H[n], ("H input mismatch at n=%d" % n, exact[n], H[n])
    # Horizontal two-seam renewal: H = D + 2 D^2 + 4 D^3 + ... = D/(1 - 2D),
    # equivalently D_n = H_n - 2 * sum_{j<n} D_j H_{n-j}.
    D2 = [0] * (nmax + 1)
    for n in range(1, nmax + 1):
        D2[n] = H[n] - 2 * sum(D2[j] * H[n - j] for j in range(1, n))
    for n in range(1, nmax + 1):
        assert seam_free[n] == D2[n], (
            "two-seam recurrence mismatch at n=%d" % n, seam_free[n], D2[n])


# ---------------------------------------------------------------------------
# Step 1: exact two-seam-free coefficients D_1..D_46 from H_1..H_46.
# ---------------------------------------------------------------------------
# H(z) = D(z) / (1 - 2 D(z))  =>  D_n = H_n - 2 sum_{j=1}^{n-1} D_j H_{n-j}.
D = [0] * (M + 1)
for n in range(1, M + 1):
    D[n] = H[n] - 2 * sum(D[j] * H[n - j] for j in range(1, n))
    assert D[n] > 0


# ---------------------------------------------------------------------------
# Step 2: vertical-seam prefix dictionaries.
# ---------------------------------------------------------------------------
# A vertical seam (after swapping x and y, i.e. lattice symmetry) is a
# boundary between occupied y-rows where max x of the lower row equals
# min x of the upper row.  A selected horizontal two-seam-free shape of
# size j excludes at most H[i-j] shapes of size i that have it as a proper
# bottom prefix at that seam.  Hence at most
#     b_l[i] = max(0, D_i - sum_{j=l}^{i-1} b_l[j] H[i-j])
# shapes of size i (i >= l) can be selected, for every l = 1..M.
# Only these counts matter; individual shapes need not be constructed.
B = [None] * (M + 1)
for l in range(1, M + 1):
    b = [0] * (M + 1)
    for i in range(l, M + 1):
        excluded = sum(b[j] * H[i - j] for j in range(l, i))
        b[i] = max(0, D[i] - excluded)
    B[l] = b


# ---------------------------------------------------------------------------
# Step 3: inductive lower bounds d_n (n = 1..N) for D_n.
# ---------------------------------------------------------------------------
# d_n starts as the exact D_n for n <= M.  For n > M:
#  (a) overlapping pivot: two horizontal two-seam-free animals of sizes
#      i and j = n+1-i are joined by identifying the rightmost site of the
#      lower one's top row with the leftmost site of the upper one's
#      bottom row.  The union has n sites, connected, overlapping
#      x-projections, hence horizontally two-seam-free, and the split is
#      recoverable.  This gives d_i * d_j possibilities.
#  (b) vertical-seam prefix of size i in [l..M] from dictionary l joined to
#      any of d_{n-i} suffixes at the vertical seam.  For fixed i all
#      outputs are distinct (the row cut after i sites is unique), and
#      taking the maximum over l is safe.  This gives
#      sum_{i=l}^M b_l[i] * d_{n-i} possibilities.
# We store the maximum of these lower bounds as d_n; by induction each d_n
# is a lower bound for the true D_n.
d = [0] * (N + 1)
for i in range(1, M + 1):
    d[i] = D[i]
for n in range(M + 1, N + 1):
    best = 0
    # overlapping pivot, i + j - 1 = n
    for i in range(2, n):
        j = n + 1 - i
        v = d[i] * d[j]
        if v > best:
            best = v
    # vertical-seam dictionaries
    for l in range(1, M + 1):
        b = B[l]
        s = 0
        for i in range(max(l, n - N), M + 1):
            if b[i] and n - i >= 1:
                s += b[i] * d[n - i]
        if s > best:
            best = s
    d[n] = best
    assert d[n] > 0


# ---------------------------------------------------------------------------
# Step 4: exact rational certificate.
# ---------------------------------------------------------------------------
# Since 0 <= d_k <= D_k for every k <= N, T(z) = sum_{k=1}^N d_k z^k is
# coefficientwise at most D(z).  All coefficients below are nonnegative, so
#
#     H(z) = D(z)/(1 - 2D(z))  >=  T(z)/(1 - 2T(z))     coefficientwise.
#
# Let r_N be the unique positive root of 2T(r_N) = 1 (T is increasing on
# (0, inf) from 0 to inf).  The right side diverges at r_N, so the radius of
# convergence of H is at most r_N and, by Cauchy-Hadamard and the existence
# of the animal growth limit lambda_H = lim H_n^(1/n) = 1/rad(H),
#
#     lambda_H >= 1/r_N.
#
# For C = p/q > 0 the test 2T(1/C) > 1 is equivalent to 1/C < r_N, i.e.
# 1/r_N > C; it is evaluated below in exact integers by clearing p^N.
def main():
    self_test()
    assert cert_holds(d, N, LO_P, LO_Q)          # rigorous lower bound
    assert not cert_holds(d, N, NEG_P, NEG_Q)    # certificate is sharp here
    # (The negative test is only a sanity check that the inequality is not
    # vacuous; it is not part of the proof.)
    out = {"interval": [LO_STR, HI_STR]}
    print(json.dumps(out))


if __name__ == "__main__":
    main()
