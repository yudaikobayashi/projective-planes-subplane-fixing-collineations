"""types_line.py -- row types on the line lam = 2m+2+2k (k given), for m = 1..mmax.
v = 2m+1+lam, K = m+1+lam, H = lam+m^2+m, p = H+1, n = p+m; "(np)" marks p not prime.
k = 1 is the curve n = (m+2)^2+1 of Theorem 1.1 (types X, Y and, for m = 3, 4, 6, 7, 8, type Z).
Usage: python types_line.py k [mmax]      (requires sympy)
"""
import sys, os
from typelib import row_types, fmt
from sympy import isprime
k = int(sys.argv[1]); mmax = int(sys.argv[2]) if len(sys.argv) > 2 else 20
for m in range(1, mmax + 1):
    lam = 2 * m + 2 + 2 * k; v = lam + 2 * m + 1; K = lam + m + 1; H = lam + m * m + m; p = H + 1
    ts = row_types(v, K, H, lam)
    print(m, "n=%d p=%d%s" % (p + m, p, "" if isprime(p) else "(np)"), [fmt(t) for t in ts])
