"""thm16_types.py -- row types on lam = 2m+6 (Theorem 1.6, Lemma 5.1 of the paper).

Setting: n = (m+2)^2 + 3, v = 4m+7, K = 3m+7, lam = 2m+6.  A row of the orbit matrix is a sequence of
non-negative integers with sum K, sum a(a-2) = m^2 - 1, at most v non-zero entries, and any two entries with
product at most lam.  The script checks:

 (1) Exact enumeration of all such rows (up to order) for 4 <= m <= 40.
     Expected: for every m >= 12 only the types X = (m+2, 2^2, 1^(2m+1)) and Y = (m+1, 2^(m+3)).
     Positive control: for 4 <= m <= 11 other types (largest entry <= m) are found, e.g. (5^8) for m = 11;
     and X, Y are found for every m >= 4.
 (2) The analytic estimates of Lemma 5.1 for the case "largest entry <= m":
       g(m) = m^2 - 2m + 12 + 42/m < m^2 - 1           (holds for m >= 9),
       (sqrt(2m+6) - 2) * (3m+7) < m^2 - 1              (holds for m >= 14).
     Expected: (2a) fails exactly for m <= 8, (2b) fails exactly for m <= 13 in [1, 10^6];
     so m = 12, 13 need the enumeration (1).
Usage: python thm16_types.py
"""
import math
from collections import Counter
try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # idle priority
except Exception:
    pass


def row_types(m):
    """All rows (non-increasing tuples of positive entries) on lam = 2m+6."""
    K, lam, T, v = 3*m + 7, 2*m + 6, m*m - 1, 4*m + 7
    out = []

    def go(rem, maxa, acc, f):
        # rem = sum still to place, entries <= maxa, f = sum a(a-2) so far
        if rem == 0:
            if f == T:
                out.append(tuple(acc))
            return
        if len(acc) >= v:
            return
        if f + max(maxa - 2, -1) * rem < T:   # each unit of sum adds at most maxa-2 (at least -1)
            return
        if f - rem > T:
            return
        for a in range(min(maxa, rem), 0, -1):
            go(rem - a, a, acc + [a], f + a*(a - 2))

    for a1 in range(K, 0, -1):               # a1 = largest entry; the others are <= lam // a1
        go(K - a1, min(a1, lam // a1), [a1], a1*(a1 - 2))
    return out


def fmt(t):
    c = Counter(t)
    return "(" + ",".join(f"{a}^{c[a]}" if c[a] > 1 else str(a) for a in sorted(c, reverse=True)) + ")"


print("(1) row types on lam = 2m+6 (exact enumeration)")
only_xy = []
for m in range(4, 41):
    ts = row_types(m)
    X = tuple([m + 2, 2, 2] + [1] * (2*m + 1))
    Y = tuple([m + 1] + [2] * (m + 3))
    other = [t for t in ts if t not in (X, Y)]
    shown = ", ".join(fmt(t) for t in other[:4]) + (", ..." if len(other) > 4 else "")
    print(f"m={m:2d}  X:{'yes' if X in ts else 'NO '}  Y:{'yes' if Y in ts else 'NO '}  other types: {len(other):3d}  {shown}")
    if not other:
        only_xy.append(m)
print("m in [4,40] with only X and Y:", only_xy[0], "..", only_xy[-1], " contiguous:", only_xy == list(range(only_xy[0], 41)))

print("(2) analytic estimates for largest entry <= m, m in [1, 10^6]")
fa = [m for m in range(1, 10**6 + 1) if not (m*m - 2*m + 12 + 42/m < m*m - 1)]
fb = [m for m in range(1, 10**6 + 1) if not ((math.sqrt(2*m + 6) - 2) * (3*m + 7) < m*m - 1)]
print("(2a) g(m) < m^2-1 fails for m in", fa)
print("(2b) (sqrt(2m+6)-2)(3m+7) < m^2-1 fails for m in", fb)
for m in (12, 13, 14):
    print(f"     m={m}: (sqrt(2m+6)-2)(3m+7) = {(math.sqrt(2*m+6)-2)*(3*m+7):.2f}, m^2-1 = {m*m-1}")
