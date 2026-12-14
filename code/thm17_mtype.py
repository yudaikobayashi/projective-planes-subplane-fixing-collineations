"""thm17_mtype.py -- row types for n = (m+2)^2 + k, k = 2j - 1 (Lemma 6.2), written separately from thm17_types.py.

A row is a multiset of positive integers with sum K = 3m+3+2j, sum a(a-2) = m^2 - 1, at most v = 4m+3+2j parts, and
product of the two largest at most lam = 2m+2+2j.  For each j the script scans m downward from 5j-1 (from where on
Lemma 6.2 gives only X = (m+2, 2^j, 1^(2m+1)) and Y = (m+1, 2^(m+1+j))) and prints the largest m with another
row type, with that type.  So only X and Y occur for every m >= m_type = (that m) + 1.
Expected m_type = 15, 15, 16, 19, 19, 24, 24, 24, 25, 27, 29, 31 for j = 3, ..., 14 (for j <= 12 as in
thm17_types.py); for example j = 14: (30, 3^20, 2^15, 1) at m = 30.
Positive control: the types found are printed and satisfy the row conditions (checked).
Usage: python thm17_mtype.py 3 14        (pure Python; about a minute)
"""
import sys
from collections import Counter
try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # idle priority
except Exception:
    pass
sys.setrecursionlimit(10000)


def find_other(j, m):
    """A row type other than X, Y (entries >= 3 enumerated, then the 2s and 1s are forced), or None."""
    K = 3 * m + 3 + 2 * j
    lam = 2 * m + 2 + 2 * j
    v = 4 * m + 3 + 2 * j
    T = m * m - 1
    X = (m + 2,) + (2,) * j + (1,) * (2 * m + 1)
    Y = (m + 1,) + (2,) * (m + 1 + j)
    found = []

    def term(parts, sa, Q):
        n1 = Q - T                     # entries 1 contribute -1 each to sum a(a-2), entries 2 contribute 0
        if n1 < 0:
            return None
        rem = K - sa - n1
        if rem < 0 or rem % 2:
            return None
        n2 = rem // 2
        if len(parts) + n1 + n2 > v:
            return None
        return tuple(parts) + (2,) * n2 + (1,) * n1

    def dfs(parts, sa, Q, cap):
        if Q - T > K - sa:
            return False
        t = term(parts, sa, Q)
        if t is not None and t != X and t != Y:
            found.append(t)
            return True
        R = K - sa
        c = min(cap, R)
        if c < 3:
            return False
        if Q + (c - 2) * R < T:
            return False
        for a in range(c, 2, -1):
            if Q + (a - 2) * R < T:
                break
            parts.append(a)
            if dfs(parts, sa + a, Q + a * (a - 2), a):
                return True
            parts.pop()
        return False

    for a1 in range(3, K + 1):
        cap = min(a1, lam // a1)
        if dfs([a1], a1, a1 * (a1 - 2), cap):
            return found[0]
    return None                        # rows with all entries <= 2 have sum a(a-2) <= 0 < m^2 - 1


def is_row(t, j, m):
    s = sorted(t, reverse=True)
    return (sum(t) == 3 * m + 3 + 2 * j and sum(a * (a - 2) for a in t) == m * m - 1
            and len(t) <= 4 * m + 3 + 2 * j and s[0] * s[1] <= 2 * m + 2 + 2 * j)


def compress(t):
    c = Counter(t)
    return '(' + ','.join(f"{a}^{c[a]}" if c[a] > 1 else f"{a}" for a in sorted(c, reverse=True)) + ')'


if __name__ == "__main__":
    j0, j1 = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (3, 14)
    res = []
    for j in range(j0, j1 + 1):
        m = 5 * j - 1
        while m >= 1:
            t = find_other(j, m)
            if t is not None:
                print(f"j={j:2d}: largest m <= 5j-1 with another type: m={m} {compress(t)} "
                      f"(row conditions: {is_row(t, j, m)}) -> m_type = {m + 1}", flush=True)
                res.append(m + 1)
                break
            m -= 1
    print("m_type for j = %d..%d:" % (j0, j1), res)
