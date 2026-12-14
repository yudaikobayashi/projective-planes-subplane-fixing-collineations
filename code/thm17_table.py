"""thm17_table.py -- the bounds of Theorem 1.7(b), (c) and the cases of Table 1 (paper, Sections 1 and 6.8).

For k = 2j - 1 and p = m^2 + 3m + 3 + 2j, an m is covered (no orbit matrix A) if m >= m_type(j) (only rows X and Y:
thm17_types.py / thm17_mtype.py for j <= 14, Lemma 6.2 for m >= max(5j-1, 19), Lemma 6.29 for m >= max(2j+4, 34))
and
  - j odd: m >= m_X(j) (no row of type X: Proposition 6.21, computed by thm17_global.py, for j <= 15;
    Proposition 6.35(a): 3j); all rows of type Y are impossible for odd j;
  - j even (version 8): m >= 3j and (j, m) != (6, 19) (no row of type X: Propositions 6.38 and 6.39), and
    m even, or mu = (m+1+j)/2 >= mu0(h), h = j/2 (no matrix all of whose rows have type Y: Proposition 6.27 for
    2 <= h <= 40, computed by thm17_allY_sharp.py; Lemma 6.12(e) for h >= 41).
m_k is the least m0 such that every m >= m0 with p prime is covered.  For Theorem 1.7(c) the script checks, for
k <= 201, that every m claimed by (c) is covered (primality not used): 3j for k = 1 mod 4, k >= 13; for k = 3 mod 4,
even m >= 3(k+1)/2 (16, 20 for k = 7, 11), odd m >= max(3(k+1)/2, 2 mu0(h) - 1 - j) for k <= 159, and odd
m >= max(2k+3, 81(k+1)/40 - 4) for k >= 19.
Expected:
  mu0(h) = 13, 16, 21, 26, 30, 34, 37, 41, 44, 48, 51, 55, 58, 62, 65, 69, 72, 76, 79 for h = 2, ..., 20 (as in
  version 7) and 83, 86, 89, 93, 96, 100, 103, 107, 110, 114, 117, 120, 124, 127, 131, 134, 138, 141, 144, 148 for
  h = 21, ..., 40; 4h+1 - mu0(h) >= 0 for 16 <= h <= 40;
  m_k = 12, 16, 16, 24, 13, 30, 24, 19, 30, 42, 37, 50 for k = 5, 7, ..., 27 (version 7: 12, 16, 16, 24, 13, 31,
  24, 37, 30, 47, 37, 55); between m_k and the least m from which on every m is covered only m with p composite;
  (c) claims only covered m, for every k <= 201; for 63 <= k <= 159 the odd bound is at most 3(k+1)/2 + 1,
  so (c) holds there for every odd m >= 3(k+1)/2;
  the open m >= max(3j, m_type(j)) with p prime for k = 3 mod 4 (all of them odd, all rows of type Y,
  and (k, m) = (11, 19), where also rows of type X are not excluded);
  the cases with p prime covered now but not in version 7 (340, 257 of them with content), and the first cases
  of Table 1 (k <= 39) among all m covered by Theorem 1.7 (for k = 3 mod 4 also the even m of (c) below m_k).
Usage: python thm17_table.py        (imports thm17_global.py and thm17_allY_sharp.py; about 15 minutes)
"""
from fractions import Fraction as Fr
from math import isqrt

import thm17_global as G
import thm17_allY_sharp as S

S.set_idle()

MTYPE = {3: 15, 4: 15, 5: 16, 6: 19, 7: 19, 8: 24, 9: 24, 10: 24, 11: 25, 12: 27, 13: 29, 14: 31}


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




MK_V7 = {5: 12, 7: 16, 9: 16, 11: 24, 13: 13, 15: 31, 17: 24, 19: 37, 21: 30, 23: 47, 25: 37, 27: 55}
MU0_PAPER = [13, 16, 21, 26, 30, 34, 37, 41, 44, 48, 51, 55, 58, 62, 65, 69, 72, 76, 79]


def ceil81(k):
    return -((-(81 * (k + 1) - 160)) // 40)


if __name__ == "__main__":
    print("== all rows Y: mu0(h) for h = 2..40 (Proposition 6.27, thm17_allY_sharp.py)", flush=True)
    MU0 = {h: S.mu0(h, verbose=False) for h in range(2, 41)}
    print("   mu0:", [MU0[h] for h in range(2, 41)])
    print("   h <= 20 as in version 7:", [MU0[h] for h in range(2, 21)] == MU0_PAPER)
    print("   odd m >= 2 mu0 - 1 - j:", [2 * MU0[h] - 1 - 2 * h for h in range(2, 41)])
    print("   4h+1 - mu0(h) for h = 16..40:", [4 * h + 1 - MU0[h] for h in range(16, 41)])
    print("== m_X(j) of version 7: Proposition 6.21 (thm17_global.py, j <= 15) and Proposition 6.35", flush=True)
    MX6 = {j: G.m_x(j) for j in range(3, 16)}

    def m_X7(j):
        new = 3 * j if j % 2 else (4 * j if j >= 6 else 5 * j - 1)
        return min(new, MX6.get(j, new))
    print("   ", {j: m_X7(j) for j in range(3, 16)})

    def mu0_of(h):
        return MU0[h] if h in MU0 else mu0_general(h)

    def mu0_v7(h):
        return MU0[h] if h <= 7 else mu0_general(h)

    def cov7(j, m):
        """version 7: no orbit matrix"""
        if m < m_type(j) or m < m_X7(j):
            return False
        return not (j % 2 == 0 and m % 2 == 1 and (m + 1 + j) // 2 < mu0_v7(j // 2))

    def cov(j, m):
        """version 8: Propositions 6.38/6.39 (even j: X rows excluded for m >= max(3j, m_type), except (6, 19))"""
        if m < m_type(j):
            return False
        if j % 2:
            return m >= m_X7(j)
        if m < 3 * j:
            return False
        if m % 2 == 0:
            return True
        if (j, m) == (6, 19):
            return False
        return (m + 1 + j) // 2 >= mu0_of(j // 2)

    def least_all(j, f=cov):
        top = max(5 * j - 1, m_type(j), 2 * mu0_of(j // 2) - 1 - j if j % 2 == 0 else 0) + 20
        assert all(f(j, m) for m in range(top, top + 100))
        m0 = top
        while m0 > 1 and f(j, m0 - 1):
            m0 -= 1
        return m0

    def p_of(j, m):
        return m * m + 3 * m + 3 + 2 * j

    print("== Theorem 1.7(b): m_k for k = 5..27 (least m0 with every m >= m0, p prime, covered)", flush=True)
    MK = {}
    for j in range(3, 15):
        k = 2 * j - 1
        m_all = least_all(j)
        m0 = m_all
        for m in range(m_all - 1, 0, -1):
            if is_prime(p_of(j, m)) and not cov(j, m):
                break
            m0 = m
        MK[k] = m0
        comp = [(m, p_of(j, m)) for m in range(m0, m_all) if not cov(j, m)]
        open_prime = [m for m in range(max(3, m0 - 12), m0) if is_prime(p_of(j, m)) and not cov(j, m)]
        newly = [(m, p_of(j, m)) for m in range(m0, MK_V7[k]) if is_prime(p_of(j, m))]
        print(f"   k={k:2d} (j={j:2d}): m_k = {m0:2d} (version 7: {MK_V7[k]:2d}); every m >= {m_all} covered")
        print(f"        not covered but p composite: {comp}")
        print(f"        p prime and newly covered: {newly}; p prime and not covered, m_k - 12 <= m < m_k: {open_prime}")
    print("   m_k:", [MK[k] for k in sorted(MK)])

    print("== Theorem 1.7(c), k = 3 mod 4: the bounds of (c) against the computed coverage (primality not used)",
          flush=True)

    def c_even(k):
        return max(3 * (k + 1) // 2, {7: 16, 11: 20}.get(k, 0))

    def c_odd(k):
        j = (k + 1) // 2
        if k <= 159:
            return max(3 * j, 2 * MU0[j // 2] - 1 - j)
        return max(2 * k + 3, ceil81(k))

    def stmt8_c(k, m):
        j = (k + 1) // 2
        if k % 4 == 1:
            return k >= 13 and m >= 3 * j
        return m >= (c_even(k) if m % 2 == 0 else c_odd(k)) or (k >= 19 and m % 2 and m >= max(2 * k + 3, ceil81(k)))

    allok = True
    for j in range(3, 102):
        k = 2 * j - 1
        top = max(5 * j - 1, 2 * k + 3, ceil81(k)) + 200
        bad = [m for m in range(1, top) if stmt8_c(k, m) and not cov(j, m)]
        allok &= not bad
        if k % 4 == 3 and (k <= 63 or k >= 155):
            print(f"   k={k:3d} (j={j:3d}): even m >= {c_even(k):3d}, odd m >= {c_odd(k):3d}; every m >= "
                  f"{least_all(j)} covered; (c) claims an uncovered m: {bad}")
        elif bad:
            print(f"   k={k:3d}: NOT OK {bad}")
    print("   (c) valid for every k <= 201 (only covered m are claimed):", allok)
    print("   63 <= k <= 159, k = 3 mod 4: the odd bound is at most 3(k+1)/2 + 1 (so every odd m >= 3(k+1)/2):",
          all(c_odd(k) <= 3 * (k + 1) // 2 + 1 for k in range(63, 160, 4)))

    print("== k = 3 mod 4, 7 <= k <= 159: m >= max(3j, m_type(j)) with p prime that remain open", flush=True)
    for j in range(4, 81, 2):
        k = 2 * j - 1
        op = [m for m in range(max(3 * j, m_type(j)), 8 * j) if is_prime(p_of(j, m)) and not cov(j, m)]
        if op:
            why = ["X rows and all rows Y" if (j, m) == (6, 19) else "all rows Y" for m in op]
            print(f"   k={k}: " + ", ".join(f"m={m} ({(m + 2) ** 2 + k},{m},{p_of(j, m)}; {w}; mu={(m + 1 + j) // 2} < "
                                            f"mu0({j // 2})={mu0_of(j // 2)})" for m, w in zip(op, why)))

    def stmt7(k, m):
        j = (k + 1) // 2
        if m >= max(15, 5 * j - 1):
            return True
        if k <= 27 and m >= MK_V7[k]:
            return True
        if k % 4 == 1:
            return k >= 13 and m >= 3 * j
        return k >= 19 and m >= max(2 * k + 3, ceil81(k))

    def stmt8(k, m):
        j = (k + 1) // 2
        return m >= max(15, 5 * j - 1) or (k <= 27 and m >= MK[k]) or stmt8_c(k, m)

    print("== p prime: covered by Theorem 1.7 now but not by version 7, k = 3 mod 4, 7 <= k <= 159", flush=True)
    tot = cont = 0
    for j in range(4, 81, 2):
        k = 2 * j - 1
        new = [m for m in range(1, 5 * j) if is_prime(p_of(j, m)) and stmt8(k, m) and not stmt7(k, m)]
        assert all(cov(j, m) for m in new)
        withc = [m for m in new if not br_excluded(m)]
        tot += len(new)
        cont += len(withc)
        if k <= 59:
            print(f"   k={k}: {len(new)} new, {len(withc)} with content: "
                  + " ".join(f"({(m + 2) ** 2 + k},{m},{p_of(j, m)})" for m in withc))
        else:
            print(f"   k={k}: {len(new)} new, {len(withc)} with content")
    print(f"   in all: {tot} new cases with p prime, {cont} of them with content (Bruck-Ryser excludes neither order)")

    print("== Table 1: first cases (n, m, p) covered by Theorem 1.7, p prime, neither order excluded by Bruck-Ryser",
          flush=True)
    for j in range(3, 21):
        k = 2 * j - 1
        if k <= 27 and k % 4 == 3 and c_even(k) < MK[k]:
            bound = f"m >= {MK[k]}, even m >= {c_even(k)}"
        elif k <= 27:
            bound = f"m >= {MK[k]}"
        elif k % 4 == 1:
            bound = f"m >= {3 * j}"
        else:
            bound = f"even m >= {c_even(k)}, odd m >= {c_odd(k)}"
        rows, trivial = [], []
        for m in range(1, 400):
            if not (stmt8(k, m) and is_prime(p_of(j, m))):
                continue
            assert cov(j, m)
            n = (m + 2) ** 2 + k
            if br_excluded(n) or br_excluded(m):
                if not rows:
                    trivial.append(m)
                continue
            fl = [s for s, c in (("m pp", is_prime_power(m)), ("n pp", is_prime_power(n))) if c]
            rows.append(f"({n},{m},{n-m}){'[' + ','.join(fl) + ']' if fl else ''}")
            if len(rows) == 3:
                break
        print(f"   k={k:2d}, {bound}: {' '.join(rows)};  earlier m with p prime (BR excludes n or m): {trivial}")
