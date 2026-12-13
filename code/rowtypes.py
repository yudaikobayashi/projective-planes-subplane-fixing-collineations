"""rowtypes.py -- the row types in the proof of the main theorem (paper, lemma on row types).

For n = (m+2)^2 + 1 a row of the orbit matrix has sum K = 3m+5 and sum a(a-2) = m^2-1, and two entries
of one row have product <= lam = 2m+4.  A row whose largest entry a1 is <= m ("type Z") has all other
entries <= c = min(a1, floor(lam/a1)).
1. Exact check for small m: for every a1 <= m, decide by dynamic programming whether such a row exists.
   Expected: Z rows exist only for m = 3, 4, 6, 7, 8 (m = 3: the row 3,3,3,2,2,1).
2. The estimate of the paper for m >= 11, evaluated numerically for 11 <= m <= 200000 (the paper proves it).
Usage: python rowtypes.py
"""
import math


def z_rows(m):
    lam, K, T = 2 * m + 4, 3 * m + 5, m * m - 1
    found = []
    for a1 in range(1, m + 1):
        c = min(a1, lam // a1)
        reach = {(a1, a1 * (a1 - 2))}          # (sum, sum a(a-2)) reachable so far
        for part in range(1, c + 1):           # add any number of entries equal to part
            frontier = set(reach)
            while frontier:
                nxt = set()
                for s, f in frontier:
                    t = (s + part, f + part * (part - 2))
                    if t[0] <= K and t not in reach:
                        reach.add(t); nxt.add(t)
                frontier = nxt
        if (K, T) in reach:
            found.append(a1)
    return found


for m in range(3, 61):
    z = z_rows(m)
    print(f"m = {m:2d}: Z rows " + (f"exist, largest entry in {z}" if z else "do not exist"))

bad = []
for m in range(11, 200001):
    lam, K, T = 2 * m + 4, 3 * m + 5, m * m - 1
    s = math.sqrt(lam)
    bound = max(m * m - 2 * m,                              # c <= 2
                (s - 2) * K,                                # c = a1 <= sqrt(lam)
                s * s + lam * K / s - 8 * m - 14,           # g at sqrt(lam)
                (lam / 3) ** 2 + 3 * K - 8 * m - 14)        # g at lam/3
    if bound >= T:
        bad.append(m)
print("estimate fails for 11 <= m <= 200000 at:", bad)
