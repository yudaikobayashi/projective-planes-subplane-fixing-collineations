"""thm17_types.py -- row types on n = (m+2)^2 + k, k = 2j - 1 (Theorem 1.7, Lemma 6.2 of the paper).

Setting: n = (m+2)^2 + k, v = n - m^2, K = n - m^2 - m, lam = n - (m+1)^2, p = n - m.  For k = 2j - 1:
v = 4m+3+2j, K = 3m+3+2j, lam = 2m+2+2j.  A row of the orbit matrix is a sequence of non-negative integers
with sum K, sum a(a-2) = m^2 - 1, at most v non-zero entries, and any two entries with product <= lam.
The two "large" types are
    X_j = (m+2, 2^j, 1^(2m+1)),        Y_j = (m+1, 2^(m+1+j)).
The script checks:

 (A) Positive controls of the enumeration: n = 26, m = 3 (k = 1) gives Cigic's types a, c, d,
     (4,2^5), (3^3,2^2,1), (5,2,1^7); k = 3, m = 11 gives (5^8) besides X and Y.
 (B) Even k: no row at all (parity), for k = 0, 2, ..., 10 and 2 <= m <= 30.  Expected: all counts 0.
 (C) For j = 1..12: the least m from which on the analytic estimates of Lemma 6.2 hold ("analytic"),
     and m_type(j), the least m such that for all m' >= m every row is X_j or Y_j (exact enumeration
     below the analytic bound).  Expected (j: analytic, m_type):
        1: 11, 9   2: 14, 12   3: 16, 15   4: 17, 15   5: 19, 16   6: 21, 19
        7: 23, 19  8: 26, 24   9: 29, 24  10: 31, 24  11: 34, 25  12: 37, 27
     j = 1, 2 agree with Lemmas 3.1 and 5.2; for j >= 4, m_type(j) <= 5j - 1.
 (D) j = 3 (k = 5), 12 <= m <= 18: only X and Y, except (6^8,3) at m = 14.
 (E) Lemma 6.2 for all j: if m >= max(5j-1, 19), every row is X_j or Y_j.  Checked exactly (integer
     arithmetic) for 1 <= j <= 400 and max(5j-1,19) <= m <= 5j+2000, and the one-line bound of the proof:
     3.4 (sqrt(2.4 M) - 2) < M - 2 at M = 20, increasing in M.  Expected: all True.
Usage: python thm17_types.py          (pure Python; seconds)
"""
import math
import sys
from collections import Counter
try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # idle priority
except Exception:
    pass


def params(m, k):
    n = (m + 2) ** 2 + k
    return n, n - m * m, n - m * m - m, n - (m + 1) ** 2, m * m - 1, n - m   # n, v, K, lam, P, p


def row_types(m, k):
    """All rows (non-increasing tuples of positive entries) for n = (m+2)^2 + k."""
    n, v, K, lam, P, p = params(m, k)
    budget = p - 1          # sum a(a-1) over the row; entries >= 3 use part of it
    out = []

    def finish(L, S1, Q):
        ones = Q - P        # entries 1 contribute -1 to sum a(a-2), entries 2 contribute 0
        if ones < 0:
            return
        rest = K - S1 - ones
        if rest < 0 or rest % 2:
            return
        t = rest // 2
        if len(L) + ones + t > v:
            return
        seq = sorted(L + [2] * t + [1] * ones, reverse=True)
        if len(seq) >= 2 and seq[0] * seq[1] > lam:
            return
        out.append(tuple(seq))

    def dfs(L, S1, Q, used, cap):
        finish(L, S1, Q)
        B = budget - used
        for a in range(min(cap, (1 + math.isqrt(1 + 4 * B)) // 2 + 1), 2, -1):
            if a * (a - 1) > B:
                continue
            B2 = B - a * (a - 1)
            Qn = Q + a * (a - 2)
            if Qn + B2 * (a - 2) / (a - 1) < P - 1e-9:   # smaller entries have a lower ratio a(a-2)/a(a-1)
                continue
            dfs(L + [a], S1 + a, Qn, used + a * (a - 1), min(a, cap))

    finish([], 0, 0)
    for a1 in range(3, math.isqrt(budget) + 3):
        if a1 * (a1 - 1) > budget:
            break
        dfs([a1], a1, a1 * (a1 - 2), a1 * (a1 - 1), min(a1, lam // a1))
    return sorted(set(out))


def X_Y(m, j):
    return tuple([m + 2] + [2] * j + [1] * (2 * m + 1)), tuple([m + 1] + [2] * (m + 1 + j))


def fmt(t):
    c = Counter(t)
    return "(" + ",".join(f"{a}^{c[a]}" if c[a] > 1 else str(a) for a in sorted(c, reverse=True)) + ")"


def analytic_ok(m, j):
    """Exact integer test of the estimates of Lemma 6.2 (largest entry >= m+1 gives X or Y; <= m impossible)."""
    k = 2 * j - 1
    n, v, K, lam, P, p = params(m, k)
    big = m > 2 * j - 1                        # implies m > j-2 and m > 2j-4
    # g(m) < m^2-1  <=>  m(2m-1) > 2cm + cd  with c = 2+2j, d = 3+2j
    c, d = 2 + 2 * j, 3 + 2 * j
    g_ok = m * (2 * m - 1) > 2 * c * m + c * d
    # (sqrt(lam)-2) K < m^2-1  <=>  lam K^2 < (2K + m^2 - 1)^2
    s_ok = lam * K * K < (2 * K + P) ** 2
    return big and g_ok and s_ok


def analytic_threshold(j, upto=20000):
    last_bad = 0
    for m in range(1, upto):
        if not analytic_ok(m, j):
            last_bad = m
    return last_bad + 1


def part_controls():
    print("== (A) controls")
    print("n=26, m=3 (k=1):", [fmt(t) for t in row_types(3, 1)])
    print("k=3, m=11:      ", [fmt(t) for t in row_types(11, 3)])


def part_even():
    print("== (B) even k: number of row types for m = 2..30 (expect all 0)")
    allzero = True
    for k in (0, 2, 4, 6, 8, 10):
        cnt = [len(row_types(m, k)) for m in range(2, 31)]
        allzero &= not any(cnt)
        print(" k =", k, cnt)
    print(" all zero:", allzero)


def part_table():
    print("== (C) analytic threshold and m_type(j)")
    for j in range(1, 13):
        an = analytic_threshold(j)
        bad = []
        for m in range(2, an):
            X, Y = X_Y(m, j)
            ts = row_types(m, 2 * j - 1)
            extra = [t for t in ts if t not in (X, Y)]
            if extra or X not in ts or Y not in ts:
                bad.append((m, [fmt(t) for t in extra][:2]))
        mt = (max(b[0] for b in bad) + 1) if bad else 2
        last = bad[-1] if bad else None
        print(f" j={j:2d} k={2*j-1:2d}  analytic={an:3d}  m_type={mt:3d}  5j-1={5*j-1:3d}  "
              f"max(5j-1,m_type)={max(5*j-1, mt):3d}  last other type: m={last[0]} {last[1]}", flush=True)


def part_j3():
    print("== (D) j = 3 (k = 5), 12 <= m <= 18")
    for m in range(12, 19):
        X, Y = X_Y(m, 3)
        ts = row_types(m, 5)
        print(f" m={m}: X,Y present: {X in ts and Y in ts}; others: {[fmt(t) for t in ts if t not in (X, Y)]}")


def part_uniform():
    print("== (E) Lemma 6.2 for all j: m >= max(5j-1, 19)")
    ok = all(analytic_ok(m, j) for j in range(1, 401) for m in range(max(5 * j - 1, 19), 5 * j + 2001))
    print(" exact check, 1 <= j <= 400, max(5j-1,19) <= m <= 5j+2000:", ok)
    f20 = 3.4 * (math.sqrt(2.4 * 20) - 2)
    print(f" 3.4(sqrt(2.4*20)-2) = {f20:.4f} < 18: {f20 < 18};  d/dM [M - 2 - 3.4 sqrt(2.4M)] = 1 - {3.4*math.sqrt(2.4)/2:.4f}/sqrt(M) > 0 for M >= 7: {1 - 3.4*math.sqrt(2.4)/2/math.sqrt(7) > 0}")
    # g-part: at m = 5j-1, (2j+2)(2j+3)/(5j-1) < j+3 for j >= 2 and 5j+7 <= 10j-3 for j >= 2
    print(" (2j+2)(2j+3) < (j+3)(5j-1) for 2 <= j <= 10^5:", all((2*j+2)*(2*j+3) < (j+3)*(5*j-1) for j in range(2, 10**5)))


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    for name, f in (("controls", part_controls), ("even", part_even), ("table", part_table),
                    ("j3", part_j3), ("uniform", part_uniform)):
        if part in (name, "all"):
            f()
