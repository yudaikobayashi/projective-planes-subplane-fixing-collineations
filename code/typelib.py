"""typelib.py -- row types of the orbit matrix (used by check_thm.py, types_line.py, typefree_map.py).

A row type is a multiset of positive integers (the non-zero entries of a row) with sum K,
sum a(a-1) = H, at most v parts, and product of the two largest parts <= lam (two entries of one
row lie in two columns with inner product lam).
"""


def row_types(v, K, H, lam):
    out = []

    def rec(rem_s, rem_h, maxpart, parts):
        if rem_s == 0:
            if rem_h == 0:
                out.append(tuple(parts))
            return
        if len(parts) >= v:
            return
        for a in range(min(maxpart, rem_s), 0, -1):
            if a * (a - 1) > rem_h:
                continue
            # the remaining sum rem_s - a with parts <= a gives at most (rem_s - a)(a - 1) for h
            if rem_h - a * (a - 1) > (rem_s - a) * (a - 1):
                continue
            new = parts + [a]
            if len(new) >= 2 and new[0] * new[1] > lam:
                continue
            rec(rem_s - a, rem_h - a * (a - 1), a, new)

    rec(K, H, K, [])
    return out


def fmt(t):
    from collections import Counter
    c = Counter(t)
    return "{" + ",".join(f"{a}" + (f"^{c[a]}" if c[a] > 1 else "") for a in sorted(c, reverse=True)) + "}"
