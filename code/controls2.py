"""controls2.py -- positive controls at the ends of the band of Theorem 1.4, and the bound for type Z on lam = 2m+4.
Orbit matrices with A A^T = A^T A = nI + lam J: PG(2,4)/Z3 and PG(2,8)/Z7 (diag(1,g,g^2), a fixed triangle, m = 1),
and (m+2)I + Paley tournament for m = 2, 4, 5 (lam = 2m+2).  Then the endpoint bound of Lemma 3.1 for m in [7, 10^6]
(expected to fail exactly for m = 7..10).
Usage: python controls2.py
"""
import ctypes, math
from collections import Counter
try: ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
except Exception: pass
def gfmul(a, b, poly, k):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> k: a ^= poly
    return r
def orbit_matrix(k, poly):
    q = 1 << k; mul = lambda a, b: gfmul(a, b, poly, k)
    # primitive g
    for g in range(2, q):
        x, o = g, 1
        while x != 1: x = mul(x, g); o += 1
        if o == q - 1: break
    inv = {a: b for a in range(1, q) for b in range(1, q) if mul(a, b) == 1}
    def norm(v):
        for c in v:
            if c: i = inv[c]; return tuple(mul(i, x) for x in v)
    sig = lambda v: norm((v[0], mul(g, v[1]), mul(mul(g, g), v[2])))
    free = [norm((1, b, c)) for b in range(1, q) for c in range(1, q)]
    def orbits(objs, f):
        seen, orbs = set(), []
        for o in objs:
            if o in seen: continue
            orb = [o]; seen.add(o); x = f(o)
            while x != o: orb.append(x); seen.add(x); x = f(x)
            orbs.append(orb)
        return orbs
    po = orbits(free, sig)
    # line [a,b,c] : a x + b y + c z = 0 ; under sigma, image line coefficients (a, b g^-1, c g^-2)
    gi = inv[g]
    lsig = lambda L: norm((L[0], mul(gi, L[1]), mul(mul(gi, gi), L[2])))
    lo = orbits(free, lsig)
    on = lambda L, P: (mul(L[0], P[0]) ^ mul(L[1], P[1]) ^ mul(L[2], P[2])) == 0
    A = [[sum(on(Lo[0], P) for P in Po) for Po in po] for Lo in lo]
    return q, A
def check(A, n, lam):
    v = len(A)
    ok = all(sum(A[i][k]*A[j][k] for k in range(v)) == (n if i == j else 0) + lam for i in range(v) for j in range(v))
    okT = all(sum(A[k][i]*A[k][j] for k in range(v)) == (n if i == j else 0) + lam for i in range(v) for j in range(v))
    return ok and okT
def rowtypes(A): return sorted({tuple(sorted((x for x in r if x), reverse=True)) for r in A})
for k, poly in ((2, 0b111), (3, 0b1011)):
    q, A = orbit_matrix(k, poly); n, m = q, 1; lam = n - (m+1)**2
    print("PG(2,%d)/Z%d: v=%d lam=%d (2m+2=%d) AAt=nI+lamJ: %s rowtypes %s" % (q, q-1, len(A), lam, 2*m+2, check(A, n, lam), rowtypes(A)))
for m in (2, 4, 5):
    v = 4*m + 3; n = m*m + 4*m + 3; lam = 2*m + 2
    QR = {(x*x) % v for x in range(1, v)}
    A = [[(m+2) if i == j else (1 if (j-i) % v in QR else 0) for j in range(v)] for i in range(v)]
    print("Paley m=%d v=%d n=%d lam=%d: AAt=nI+lamJ: %s rowtypes %s" % (m, v, n, lam, check(A, n, lam), rowtypes(A)))
# Z-freeness on lam = 2m+4 by the Theorem-2 style endpoint bound (endpoints sqrt(lam) and m)
bad = []
for m in range(7, 10**6 + 1):
    lam = 2*m + 4; S = 3*m + 5
    g1 = S * (math.sqrt(lam) - 2); gm = m*m + S*(lam/m - 2) - lam
    if not (max(g1, gm) < m*m - 1): bad.append(m)
print("lam=2m+4: endpoint bound fails for m in [7,1e6]:", bad)
