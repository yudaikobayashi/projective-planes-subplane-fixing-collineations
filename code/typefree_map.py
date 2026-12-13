"""typefree_map.py -- for each m <= M and each lam in [0, C*m], does a row type exist?
Row type: multiset of positive integers, sum K = m+1+lam, sum a(a-1) = H = lam+m^2+m, at most v = 2m+1+lam
parts, product of the two largest <= lam.  Prints whether the band 0 < lam < 2m+2 of Theorem 1.4 is free of
types, and which lam outside the band have no type (expected: none of even lam; odd lam never has a type,
by parity, which is the case p = 2).
Usage: python typefree_map.py M C
"""
import sys, os
from typelib import row_types
M = int(sys.argv[1]); C = int(sys.argv[2])  # lam up to C*m
for m in range(1, M + 1):
    free = []
    for lam in range(0, C * m + 1):
        v = 2*m+1+lam; K = m+1+lam; H = lam+m*m+m
        if not row_types(v, K, H, lam):
            free.append(lam)
    print(m, "band(0<lam<2m+2) all free:", all(l in free for l in range(1, 2*m+2)), "free outside band:", [l for l in free if l == 0 or l >= 2*m+2], flush=True)
