"""isoA.py -- implementation 2 (pure Python + networkx), independent of enumA.c.

Breadth-first, one row at a time, with FULL isomorphism rejection of partial matrices
(rows unordered; equivalence = row and column permutations), instead of enumA's doubly
lexical order.  New rows are generated up to the stabiliser-free reduction "columns that
are identical in the current partial matrix are interchangeable" (so within such a class
the new row's entries may be taken non-increasing); the result is then reduced up to
isomorphism anyway, so this loses nothing.
Constraints for a k-row partial matrix (target: NN=17 K=14 H=22 L=10):
  each row: sum K, sum a(a-1) = H, distinct rows inner product L;
  each column (partial): sum <= K, sum a(a-1) <= H, distinct columns inner product <= L,
  and the column can still be completed with NN-k further entries (min spread bound).
Usage: python isoA.py NN K H L   -> writes isoA_<params>_level<k>.txt (reps) and prints counts.
Resumable: if a level file exists it is loaded instead of recomputed.
"""
import sys, os, itertools
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

NN, K, H, L = map(int, sys.argv[1:5])
VMAX = max(v for v in range(K + 1) if v * (v - 1) <= H)
DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "isoA_out")
os.makedirs(DIR, exist_ok=True)
TAG = f"{NN}_{K}_{H}_{L}"


def min_spread(s, R):
    q, r = divmod(s, R)
    return (R - r) * q * (q - 1) + r * (q + 1) * q


def col_ok(cols, R):
    """cols: list of column vectors (tuples) of the partial matrix; R rows still to come"""
    for c in cols:
        s = sum(c); h = sum(a * (a - 1) for a in c)
        if s > K or h > H:
            return False
        if R == 0:
            if s != K or h != H:
                return False
        else:
            if min_spread(K - s, R) > H - h:
                return False
            if s == K and h != H:
                return False
    for c1, c2 in itertools.combinations(cols, 2):
        ip = sum(a * b for a, b in zip(c1, c2))
        if ip > L or (R == 0 and ip != L):
            return False
    return True


def new_rows(M):
    """all rows r (up to permutations inside classes of identical columns of M) such that
    M + r satisfies the row conditions."""
    k = len(M)
    cols = [tuple(M[i][j] for i in range(k)) for j in range(NN)]
    order = sorted(range(NN), key=lambda j: cols[j])
    classes = [list(g) for _, g in itertools.groupby(order, key=lambda j: cols[j])]
    res = []
    row = [0] * NN
    ips = [0] * k
    seq = [j for cl in classes for j in cl]
    csum = [sum(c) for c in cols]
    chh = [sum(a * (a - 1) for a in c) for c in cols]
    cip = [[sum(a * b for a, b in zip(cols[x], cols[y])) for y in range(NN)] for x in range(NN)]
    first_in_class = set(cl[0] for cl in classes)
    prev_in_class = {}
    for cl in classes:
        for a, b in zip(cl, cl[1:]):
            prev_in_class[b] = a

    # suffix maxima of each existing row along the column order seq (for reachability of L)
    sufmax = [[0] * (NN + 1) for _ in range(k)]
    for i in range(k):
        for t in range(NN - 1, -1, -1):
            sufmax[i][t] = max(sufmax[i][t + 1], M[i][seq[t]])

    def max_h(rem):  # largest sum b(b-1) with sum b = rem, 0 <= b <= VMAX
        q, r = divmod(rem, VMAX)
        return q * VMAX * (VMAX - 1) + r * (r - 1)

    def rec(t, s, h):
        if t == NN:
            if s == K and h == H and all(x == L for x in ips):
                res.append(tuple(row))
            return
        rem, hp, R = K - s, H - h, NN - t
        if min_spread(rem, R) > hp or max_h(rem) < hp:
            return
        for i in range(k):
            if L - ips[i] > rem * sufmax[i][t]:
                return
        j = seq[t]
        hi = min(VMAX, K - s)
        if j in prev_in_class:
            hi = min(hi, row[prev_in_class[j]])
        for v in range(hi, -1, -1):
            if h + v * (v - 1) > H:
                continue
            if csum[j] + v > K or chh[j] + v * (v - 1) > H:
                continue
            if v and any(row[seq[u]] and cip[seq[u]][j] + row[seq[u]] * v > L for u in range(t)):
                continue
            bad = False
            for i in range(k):
                ips[i] += M[i][j] * v
                if ips[i] > L:
                    bad = True
            if not bad:
                row[j] = v
                rec(t + 1, s + v, h + v * (v - 1))
                row[j] = 0
            for i in range(k):
                ips[i] -= M[i][j] * v
    rec(0, 0, 0)
    return res


# ---- fast candidate rows: table of all rows with sum K and sum a(a-1) = H, filtered by numpy ----
import numpy as np
_TABLE = None
_TABLEF = None


def row_table():
    """all vectors of length NN with sum K, sum a(a-1) = H, such that no two entries have
    product > L (two entries of one row lie in two columns whose inner product is L, and all
    terms are >= 0).  For the target this drops exactly type {4,3,2,2,1,1,1}."""
    global _TABLE
    if _TABLE is not None:
        return _TABLE
    types = []
    def rec(prefix, s, h, mx):
        if s == K:
            if h == H and len(prefix) <= NN:
                types.append(tuple(prefix))
            return
        for v in range(min(mx, K - s), 0, -1):
            if h + v * (v - 1) <= H:
                rec(prefix + [v], s + v, h + v * (v - 1), v)
    rec([], 0, 0, VMAX)
    types = [t for t in types if len(t) < 2 or t[0] * t[1] <= L]
    out = []
    for t in types:
        # place distinct values one value at a time into free positions
        vals = sorted(set(t), reverse=True)
        cnts = [t.count(v) for v in vals]
        def place(i, free, vec):
            if i == len(vals):
                out.append(vec[:]); return
            for pos in itertools.combinations(free, cnts[i]):
                for p_ in pos: vec[p_] = vals[i]
                place(i + 1, [f for f in free if f not in pos], vec)
                for p_ in pos: vec[p_] = 0
        place(0, list(range(NN)), [0] * NN)
    global _TABLEF
    _TABLE = np.array(out, dtype=np.int8)
    _TABLEF = _TABLE.astype(np.float32)
    print("row table", len(out), "types", types, flush=True)
    return _TABLE


def new_rows_np(M):
    T = row_table()
    k = len(M)
    idx = np.arange(len(T))
    for i in range(k):
        if i == 0:  # BLAS on the whole table (exact: small integers in float32)
            d = _TABLEF @ np.array(M[0], dtype=np.float32)
            idx = idx[d == L]
        else:
            mi = np.array(M[i], dtype=np.int16)
            d = T[idx].astype(np.int16) @ mi
            idx = idx[d == L]
        if len(idx) == 0:
            return []
    C = T[idx]
    # columns identical in M are interchangeable: keep entries non-increasing inside each class
    cols = [tuple(M[i][j] for i in range(k)) for j in range(NN)]
    keep = np.ones(len(C), dtype=bool)
    for a in range(NN):
        for b in range(a + 1, NN):
            if cols[a] == cols[b]:
                keep &= C[:, a] >= C[:, b]
                break  # chain a -> next equal column b suffices
    C = C[keep]
    if len(C) and k:
        # vectorised necessary column conditions (the exact check col_ok is still applied later)
        Mi = np.array(M, dtype=np.int16)
        CS = Mi.sum(axis=0); CH = (Mi * (Mi - 1)).sum(axis=0); CIP = Mi.T @ Mi
        C16 = C.astype(np.int16)
        ok = ((CS + C16) <= K).all(axis=1) & ((CH + C16 * (C16 - 1)) <= H).all(axis=1)
        C16 = C16[ok]; C = C[ok]
        if len(C):
            iu = np.triu_indices(NN, 1)
            P = (C16[:, :, None] * C16[:, None, :])[:, iu[0], iu[1]] + CIP[iu]
            C = C[(P <= L).all(axis=1)]
    return [tuple(int(x) for x in r) for r in C]


def graph(M):
    """bipartite graph: one node per row, one node per CLASS of identical columns (labelled with
    the class size), edge weight = entry.  Rows of a partial matrix are distinct, and identical
    columns are interchangeable, so two partial matrices are equivalent under row/column
    permutations iff these labelled graphs are isomorphic.  (Merging twin columns avoids the
    VF2 blow-up on many interchangeable columns.)"""
    G = nx.Graph()
    k = len(M)
    for i in range(k):
        G.add_node(("r", i), t="r")
    cls = {}
    for j in range(NN):
        cls.setdefault(tuple(M[i][j] for i in range(k)), []).append(j)
    for c, js in cls.items():
        G.add_node(("c", c), t="c%d" % len(js))
        for i, a in enumerate(c):
            if a:
                G.add_edge(("r", i), ("c", c), w=a)
    return G


def inv(M):
    rows = tuple(sorted(tuple(sorted(r)) for r in M))
    cols = tuple(sorted(tuple(sorted(c)) for c in zip(*M)))
    G = graph(M)
    wl = nx.weisfeiler_lehman_graph_hash(G, node_attr="t", edge_attr="w", iterations=4)
    return (rows, cols, wl)


def iso(M1, M2):
    G1, G2 = graph(M1), graph(M2)
    gm = GraphMatcher(G1, G2, node_match=lambda a, b: a["t"] == b["t"],
                      edge_match=lambda a, b: a["w"] == b["w"])
    return gm.is_isomorphic()


def save(level, reps):
    fn = os.path.join(DIR, f"isoA_{TAG}_level{level}.txt")
    with open(fn + ".tmp", "w") as f:
        for M in reps:
            f.write(" ".join("".join(map(str, r)) for r in M) + "\n")
        f.write("END %d\n" % len(reps))
    os.replace(fn + ".tmp", fn)


def load(level):
    fn = os.path.join(DIR, f"isoA_{TAG}_level{level}.txt")
    if not os.path.exists(fn):
        return None
    lines = open(fn).read().split("\n")
    if not any(l.startswith("END") for l in lines):
        return None
    reps = []
    for l in lines:
        if l and not l.startswith("END"):
            reps.append([list(map(int, w)) for w in l.split()])
    return reps


def main():
    reps = load(0)
    if reps is None:
        reps = [[]]
        save(0, reps)
    for level in range(1, NN + 1):
        nxt = load(level)
        if nxt is None:
            buckets = {}
            nxt = []
            R = NN - level
            start = 0
            pfn = os.path.join(DIR, f"isoA_{TAG}_level{level}.partial")
            if os.path.exists(pfn):  # resume inside a level: parents < start are done
                lines = open(pfn).read().split("\n")
                start = int(lines[0].split()[1])
                for l in lines[1:]:
                    if l:
                        M2 = [list(map(int, w)) for w in l.split()]
                        buckets.setdefault(inv(M2), []).append(M2)
                        nxt.append(M2)
                print(f"level {level}: resume at parent {start}/{len(reps)}, {len(nxt)} classes so far", flush=True)
            for pi in range(start, len(reps)):
                M = reps[pi]
                if pi % 10 == 0 and pi > start:
                    with open(pfn + ".tmp", "w") as f:
                        f.write(f"NEXT {pi}\n")
                        for X in nxt:
                            f.write(" ".join("".join(map(str, r)) for r in X) + "\n")
                    os.replace(pfn + ".tmp", pfn)
                    print(f"  level {level}: parent {pi}/{len(reps)}, {len(nxt)} classes", flush=True)
                for r in new_rows_np(M):
                    M2 = M + [list(r)]
                    if not col_ok(list(zip(*M2)), R):
                        continue
                    key = inv(M2)
                    bl = buckets.setdefault(key, [])
                    if any(iso(M2, X) for X in bl):
                        continue
                    bl.append(M2)
                    nxt.append(M2)
            save(level, nxt)
            if os.path.exists(pfn):
                os.remove(pfn)
        print(f"level {level}: {len(nxt)} classes", flush=True)
        reps = nxt
        if not reps:
            print("no completion: no matrix exists")
            return
    print("full matrices (up to row/column permutations):", len(reps))
    for M in reps:
        print(" ".join("".join(map(str, r)) for r in M))


if __name__ == "__main__":
    main()
