"""check_thm.py -- numerical checks for Theorems 1.1 and 1.4 of the paper.
(1a) Theorem 1.4 (band): the bound (sqrt(2m)-2)(3m+1) < m^2-1 for 1 <= m <= 10^6 (the paper proves it for all m).
(1b) Theorem 1.4: exact enumeration of row types (typelib.row_types) for every even lam with 0 < lam < 2m+2, m <= 40.
     Expected: no case has a row type.
(3)  m = 6 (n = 65, p = 59): the row types and which values occur in which type (X, Y, Z).
Usage: python check_thm.py
"""
import sys, os, math
from typelib import row_types, fmt
bad = [m for m in range(1, 10**6 + 1) if not ((math.sqrt(2*m) - 2) * (3*m + 1) < m*m - 1 or m == 1)]
print("(1a) analytic bound fails for m in", bad[:10])
fails = []
for m in range(1, 41):
    for lam in range(2, 2*m + 2, 2):
        if row_types(2*m+1+lam, m+1+lam, lam+m*m+m, lam):
            fails.append((m, lam))
print("(1b) band cases with a row type (m<=40):", fails)
m = 6; lam = 2*m+4
ts = row_types(2*m+1+lam, m+1+lam, lam+m*m+m, lam)
print("(3) m=6 types:", [fmt(t) for t in ts])
for val in sorted({a for t in ts for a in t}):
    print("   value", val, "in", [fmt(t) for t in ts if val in t])
