"""thm17_table.py -- the bounds m_k of Theorem 1.7(b) and the cases of Table 1 (paper, Sections 1 and 6.5; Proposition 6.23).

For k = 2j - 1, 5 <= k <= 27, and p = m^2 + 3m + 3 + 2j, an m is covered if
  - m >= m_type(j): only rows X and Y (thm17_types.py for j <= 12, thm17_mtype.py for j = 13, 14);
  - m >= m_X(j): no row of type X (Proposition 6.21: thm17_global.py, and Lemma 6.7 for m >= 5j-1);
  - j odd, or m even, or mu = (m+1+j)/2 >= mu0(h), h = j/2: no matrix with all rows Y (Section 6.3; Lemmas 6.11, 6.12).
m_k is the least m0 such that every m >= m0 with p prime is covered.
The all-Y thresholds mu0(h) are recomputed here: the least mu0 such that the conditions (i)-(iv) of Lemma 6.11
hold for every mu0 <= mu <= 6h (above, Lemma 6.12(c)); this is Lemma 6.12(d), with the rational upper bound eps < (4h-1)/(4(mu-h)+2) and
the least z0 allowed by (ii) (f3, f4 decrease in eps, so the bound is safe).  Positive control: they fail at mu0-1.
Expected:
  mu0 = 9, 14, 18, 22, 26, 31, 36 for h = 1, ..., 7 (fails at mu0 - 1);
  m_k = 12, 16, 18, 24, 22, 31, 24, 37, 35, 48, 40, 56 for k = 5, 7, ..., 27;
  between m_k and max(m_type, m_X) only m with p composite; for k = 23, 27 the open m just below m_k are
  m = 47, 55 (all rows Y, p = 2377, 3221 prime);
  first cases with neither order excluded by Bruck-Ryser, e.g. k = 7: (407, 18, 389), k = 9: (685, 24, 661).
Usage: python thm17_table.py        (imports thm17_global.py; about two minutes)
"""
import math
from fractions import Fraction as Fr
try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # idle priority
except Exception:
    pass
import thm17_global as G

MTYPE = {3: 15, 4: 15, 5: 16, 6: 19, 7: 19, 8: 24, 9: 24, 10: 24, 11: 25, 12: 27, 13: 29, 14: 31}


# ---------- all rows Y: conditions of Lemma 6.11 ----------
def f3(s, e):
    return (s + 1 + e) * (1 - 3 * e - e * e) - 9


def f4(s, e):
    return s * (1 - 2 * e - e * e) - (8 + 7 * e + 4 * e * e + e ** 3)


def L_ok(mu, h):
    Rs = 4 * mu - 2 - 4 * h
    c0 = 4 * mu * mu - 6 * mu * (1 + h)
    L = Fr(c0 * c0, 2 * mu) + Fr((4 * mu * mu - 2 * mu * h - c0) ** 2, Rs) + 2 * mu * h * h
    Lp = Fr(c0, mu) - Fr(2 * (4 * mu * mu - 2 * mu * h - c0), Rs)
    return L - (4 * mu ** 3 + 2 * mu ** 2 - 4 * mu * h * (mu - h)) > 0 and Lp > 0


def allY_ok(mu, h):
    e = Fr(4 * h - 1, 4 * (mu - h) + 2)          # > eps
    Rs = 4 * mu - 2 - 4 * h
    if not (mu > 5 * h and e < Fr(2469, 10000) and L_ok(mu, h)):   # 2cos(2pi/7) - 1 = 0.24697...
        return False, None
    for z in range(6, Rs):
        if f3(z + 1, e) > 0 and f4(z + 1, e) > 0:
            return (Rs - z > 2 * mu and Rs >= 2 * z - 1), z
    return False, None


def mu0(h):
    top = 6 * h if h >= 4 else 1000
    mu = top
    assert allY_ok(top, h)[0]
    while allY_ok(mu - 1, h)[0]:
        mu -= 1
    assert all(allY_ok(u, h)[0] for u in range(mu, top + 1))
    return mu


# ---------- number theory ----------
def is_prime(q):
    if q < 2:
        return False
    i = 2
    while i * i <= q:
        if q % i == 0:
            return False
        i += 1
    return True


def sum2sq(q):
    return any(math.isqrt(q - a * a) ** 2 == q - a * a for a in range(math.isqrt(q) + 1))


def br_excluded(q):
    return q % 4 in (1, 2) and not sum2sq(q)


def is_prime_power(q):
    for r in range(2, q + 1):
        if q % r == 0:
            while q % r == 0:
                q //= r
            return q == 1
    return False


if __name__ == "__main__":
    print("== all rows Y: mu0(h) (Lemma 6.12), and the conditions at mu0 - 1 (control)")
    MU0 = {}
    for h in range(1, 8):
        MU0[h] = mu0(h)
        print(f"   h={h} (j={2*h}): mu0 = {MU0[h]} (odd m >= {2*MU0[h]-1-2*h}), z0 at mu0 = {allY_ok(MU0[h], h)[1]};"
              f" conditions at mu0-1: {allY_ok(MU0[h]-1, h)[0]}")
    print("== m_X(j) from thm17_global.py")
    MX = {j: G.m_x(j) for j in range(3, 15)}
    print("  ", MX)
    print("== Theorem 1.7(b): m_k")
    MK = {}
    for j in range(3, 15):
        k = 2 * j - 1
        p = lambda m: m * m + 3 * m + 3 + 2 * j
        floor = max(MTYPE[j], MX[j])

        def cov(m):
            if m < floor:
                return False
            if j % 2 == 0 and m % 2 == 1 and (m + 1 + j) // 2 < MU0[j // 2]:
                return False
            return True
        top = max(5 * j - 1, floor) + 12
        m0 = top
        assert all(cov(m) for m in range(top, top + 200))
        for m in range(top - 1, 0, -1):
            if is_prime(p(m)) and not cov(m):
                break
            m0 = m
        MK[k] = m0
        comp = [m for m in range(m0, top) if not cov(m)]
        open_prime = [m for m in range(max(3 * j, m0 - 12), m0) if is_prime(p(m)) and not cov(m)]
        print(f"   k={k:2d} (j={j:2d}): m_k = {m0:2d}  [m_type {MTYPE[j]}, m_X {MX[j]}, all-Y odd m >= "
              f"{2*MU0[j//2]-1-j if j % 2 == 0 else '-'}]; not covered but p composite: "
              f"{[(m, p(m)) for m in comp]}; p prime and not covered, 3j <= m < m_k: {open_prime}")
    print("   m_k:", [MK[k] for k in sorted(MK)])
    print("== Table 1: first cases (n, m, p), m >= m_k, p prime, neither order excluded by Bruck-Ryser")
    for k in sorted(MK):
        rows = []
        for m in range(MK[k], 400):
            n = (m + 2) ** 2 + k
            if is_prime(n - m) and not br_excluded(n) and not br_excluded(m):
                fl = [s for s, c in (("m pp", is_prime_power(m)), ("n pp", is_prime_power(n))) if c]
                rows.append(f"({n},{m},{n-m}){'[' + ','.join(fl) + ']' if fl else ''}")
            if len(rows) == 3:
                break
        trivial = [(m, (m + 2) ** 2 + k) for m in range(MK[k], rows and int(rows[0].split(',')[1]) or MK[k])
                   if is_prime((m + 2) ** 2 + k - m)]
        print(f"   k={k:2d}, m >= {MK[k]:2d}: {' '.join(rows)};  earlier m with p prime (BR excludes n or m): "
              f"{[m for m, n in trivial]}")
