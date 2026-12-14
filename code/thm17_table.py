"""thm17_table.py -- the bounds of Theorem 1.7(b), (c) and the cases of Table 1 (paper, Sections 1 and 6.7).

For k = 2j - 1 and p = m^2 + 3m + 3 + 2j, an m is covered (no orbit matrix A) if
  - m >= m_type(j): only rows X and Y (thm17_types.py / thm17_mtype.py for j <= 14, Lemma 6.2 for
    m >= max(5j-1, 19); Lemma 6.29 for m >= max(2j+4, 34));
  - m >= m_X(j): no row of type X (Proposition 6.21, computed by thm17_global.py, for j <= 15; Proposition 6.35:
    3j for odd j >= 3, 4j for even j >= 6; Lemma 6.7 for m >= 5j-1);
  - j odd, or m even, or mu = (m+1+j)/2 >= mu0(h), h = j/2: no matrix all of whose rows have type Y
    (Proposition 6.27 for 2 <= h <= 7, computed by thm17_allY_sharp.py; Lemma 6.12(c) for mu >= 6h and
    Lemma 6.12(e) for h >= 8).
m_k is the least m0 such that every m >= m0 with p prime is covered.  For Theorem 1.7(c) the script prints, for
k <= 201, the least m0 such that every m >= m0 is covered (primality not used) and compares it with the bound
of (c): 3j for k = 2j-1 = 1 mod 4, k >= 13 (16 for k = 9), and max(2k+3, 81(k+1)/40 - 4) for k = 3 mod 4, k >= 19.
Expected:
  mu0(h) = 13, 16, 21, 26, 30, 34 for h = 2, ..., 7;
  m_X(j) = 9, 16, 15, 24, 21, 32, 27, 40, 33, 47, 39, 55 for j = 3, ..., 14;
  m_k = 12, 16, 16, 24, 13, 31, 24, 37, 30, 47, 37, 55 for k = 5, 7, ..., 27 (for k = 13, 21, 25 the bounds
  without primality are 21, 33, 39, and p is composite for 13 <= m <= 20, 30 <= m <= 32 and m = 37, 38);
  between m_k and the computed bounds only m with p composite;
  the bound of (c) is never below the computed one (for even j it is larger, by 1 except for k = 23, 27 where
  it is larger by 2; the even m = 4j = 2k+2 is covered as well);
  the m with p prime that are covered now but not in version 6, and the first cases of Table 1
  (for 29 <= k <= 39 under the bound of Theorem 1.7(c)).
Usage: python thm17_table.py        (imports thm17_global.py and thm17_allY_sharp.py; about two minutes)
"""
from fractions import Fraction as Fr
from math import isqrt

import thm17_global as G
import thm17_allY_sharp as S

S.set_idle()

MTYPE = {3: 15, 4: 15, 5: 16, 6: 19, 7: 19, 8: 24, 9: 24, 10: 24, 11: 25, 12: 27, 13: 29, 14: 31}
MK_V6 = {5: 12, 7: 16, 9: 18, 11: 24, 13: 22, 15: 31, 17: 24, 19: 37, 21: 35, 23: 48, 25: 40, 27: 56}


def m_type(j):
    return MTYPE[j] if j in MTYPE else max(2 * j + 4, 34)


def allY_44(h, mu):
    """conditions (i)-(iv) of Lemma 6.11 with z0 = 44 (Lemma 6.12(e)), exact"""
    e = S.eps_bounds(h, mu)[1]
    Rr = 4 * mu - 2 - 4 * h
    f3 = (45 + 1 + e) * (1 - 3 * e - e * e) - 9
    f4 = 45 * (1 - 2 * e - e * e) - (8 + 7 * e + 4 * e * e + e ** 3)
    return (mu > 5 * h and S.G_LO ** 2 + 2 * (mu - h) * S.G_LO - mu > 0 and e <= Fr(3, 10) and f3 > 0 and f4 > 0
            and Rr - 44 > 2 * mu and Rr >= 87 and 4 * mu * mu - (26 + 20 * h) * mu + 16 * h * h + 36 * h + 18 > 0
            and mu > 3 * h + 3)


_mu44 = {}


def mu0_general(h):
    """least mu from which on all rows Y are excluded, for h >= 8 (Lemma 6.12(e), and (c) for mu >= 6h)"""
    if h not in _mu44:
        mu = 5 * h + 1
        while not allY_44(h, mu) and mu < 6 * h:
            mu += 1
        _mu44[h] = mu
    return _mu44[h]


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
    return any(isqrt(q - a * a) ** 2 == q - a * a for a in range(isqrt(q) + 1))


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
    print("== all rows Y: mu0(h) for h = 2..7 (Proposition 6.27, thm17_allY_sharp.py)")
    MU0 = {}
    for h in range(2, 8):
        MU0[h] = S.mu0(h, verbose=False)
    print("   mu0:", MU0)
    print("== m_X(j): Proposition 6.21 (thm17_global.py, j <= 15) and Proposition 6.35 (3j odd, 4j even >= 6)")
    MX6 = {j: G.m_x(j) for j in range(3, 16)}

    def m_X(j):
        new = 3 * j if j % 2 else (4 * j if j >= 6 else 5 * j - 1)
        return min(new, MX6.get(j, new))
    print("   version 6:", MX6)
    print("   now:      ", {j: m_X(j) for j in range(3, 16)})

    def mu0_of(h):
        return MU0[h] if h in MU0 else mu0_general(h)

    def cov(j, m):
        if m < m_type(j) or m < m_X(j):
            return False
        if j % 2 == 0 and m % 2 == 1 and (m + 1 + j) // 2 < mu0_of(j // 2):
            return False
        return True

    def least_all(j):
        top = max(5 * j - 1, m_type(j)) + 20
        assert all(cov(j, m) for m in range(top, top + 100))
        m0 = top
        while m0 > 1 and cov(j, m0 - 1):
            m0 -= 1
        return m0

    print("== Theorem 1.7(b): m_k for k = 5..27")
    MK = {}
    for j in range(3, 15):
        k = 2 * j - 1
        p = lambda m: m * m + 3 * m + 3 + 2 * j
        m_all = least_all(j)
        m0 = m_all
        for m in range(m_all - 1, 0, -1):
            if is_prime(p(m)) and not cov(j, m):
                break
            m0 = m
        MK[k] = m0
        comp = [(m, p(m)) for m in range(m0, m_all) if not cov(j, m)]
        open_prime = [m for m in range(max(3, m0 - 12), m0) if is_prime(p(m)) and not cov(j, m)]
        newly = [(m, p(m)) for m in range(m0, MK_V6[k]) if is_prime(p(m))]
        ay = f"odd m >= {2 * MU0[j // 2] - 1 - j}" if j % 2 == 0 else "-"
        print(f"   k={k:2d} (j={j:2d}): m_k = {m0:2d} (version 6: {MK_V6[k]:2d})  [m_type {m_type(j)}, m_X {m_X(j)}, all Y: {ay}]")
        print(f"        not covered but p composite: {comp}; p prime and newly covered: {newly};"
              f" p prime and not covered, m_k - 12 <= m < m_k: {open_prime}")
    print("   m_k:", [MK[k] for k in sorted(MK)])

    print("== Theorem 1.7(c): least m0 with every m >= m0 covered (primality not used), against the bound of (c)")
    allok = True
    for j in range(3, 102):
        k = 2 * j - 1
        m_all = least_all(j)
        if j % 2:
            claim = 16 if k == 9 else (3 * j if k >= 13 else None)
        else:
            claim = max(2 * k + 3, -((-(81 * (k + 1) - 160)) // 40)) if k >= 19 else None
        ok = claim is None or claim >= m_all
        allok &= ok
        if k <= 61 or not ok or j >= 99:
            print(f"   k={k:3d} (j={j:3d}): computed {m_all:3d}, bound of (c): {claim}, {'ok' if ok else 'NOT OK'}")
    print("   bound of (c) valid for every k <= 201:", allok)
    print("   least k = 3 mod 4 with 81(k+1)/40 - 4 > 2k+3:",
          next(k for k in range(19, 10 ** 4, 4) if 81 * (k + 1) - 160 > 40 * (2 * k + 3)))
    print("   29 <= k <= 61: m with p prime between the bound of (c) and the bound (5k+3)/2 of (a):")
    for j in range(15, 32):
        k = 2 * j - 1
        lo = 3 * j if j % 2 else max(2 * k + 3, -((-(81 * (k + 1) - 160)) // 40))
        p = lambda m: m * m + 3 * m + 3 + 2 * j
        print(f"      k={k}: {[m for m in range(lo, 5 * j - 1) if is_prime(p(m))]}")

    print("== Table 1: first cases (n, m, p), m >= m_k, p prime, neither order excluded by Bruck-Ryser")
    for j in range(15, 21):
        k = 2 * j - 1
        MK[k] = 3 * j if j % 2 else max(2 * k + 3, -((-(81 * (k + 1) - 160)) // 40))
    for k in sorted(MK):
        rows = []
        for m in range(MK[k], 400):
            n = (m + 2) ** 2 + k
            if is_prime(n - m) and not br_excluded(n) and not br_excluded(m):
                fl = [s for s, c in (("m pp", is_prime_power(m)), ("n pp", is_prime_power(n))) if c]
                rows.append(f"({n},{m},{n-m}){'[' + ','.join(fl) + ']' if fl else ''}")
            if len(rows) == 3:
                break
        first = int(rows[0].split(",")[1])
        trivial = [m for m in range(MK[k], first) if is_prime((m + 2) ** 2 + k - m)]
        print(f"   k={k:2d}, m >= {MK[k]:2d}: {' '.join(rows)};  earlier m with p prime (BR excludes n or m): {trivial}")
