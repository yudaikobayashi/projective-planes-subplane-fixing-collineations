"""stages.py -- stage-by-stage comparison of the two implementations.

Reads the partial matrices (nodes) printed by `enumA NN K H L NN 0 1` and the per-stage class
representatives written by isoA.py (isoA_out/isoA_<NN>_<K>_<H>_<L>_level<k>.txt).
For each number of rows k it
  1. keeps the enumA nodes whose columns can still be completed (the same column conditions
     that enumA checks on entering a node and that isoA applies before keeping a matrix:
     column sum <= K, column sum a(a-1) <= H, distinct columns inner product <= L,
     completable with the remaining NN-k rows),
  2. sorts them into classes under row and column permutations,
  3. checks that these classes are exactly the isoA classes of stage k.
Usage: python stages.py NN K H L nodes_file isoA_out_dir
"""
import sys, os, itertools
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

NN, K, H, L = map(int, sys.argv[1:5])
nodes_fn, isodir = sys.argv[5], sys.argv[6]


def min_spread(s, R):
    q, r = divmod(s, R)
    return (R - r) * q * (q - 1) + r * (q + 1) * q


def columns_ok(M):
    R = NN - len(M)
    cols = list(zip(*M))
    for c in cols:
        s = sum(c); h = sum(a * (a - 1) for a in c)
        if s > K or h > H:
            return False
        if R == 0 and (s != K or h != H):
            return False
        if R > 0 and (min_spread(K - s, R) > H - h or (s == K and h != H)):
            return False
    for c1, c2 in itertools.combinations(cols, 2):
        ip = sum(a * b for a, b in zip(c1, c2))
        if ip > L or (R == 0 and ip != L):
            return False
    return True


def to_graph(M):
    """rows -> nodes, classes of equal columns -> one node labelled by the class size,
    edge labelled by the entry (zero entries: no edge)."""
    G = nx.Graph()
    for i in range(len(M)):
        G.add_node(("r", i), lab="row")
    cls = {}
    for c in zip(*M):
        cls[c] = cls.get(c, 0) + 1
    for c, m in cls.items():
        G.add_node(("c", c), lab="col%d" % m)
        for i, a in enumerate(c):
            if a:
                G.add_edge(("r", i), ("c", c), e=a)
    return G


def key(M):
    G = to_graph(M)
    return (tuple(sorted(tuple(sorted(r)) for r in M)),
            nx.weisfeiler_lehman_graph_hash(G, node_attr="lab", edge_attr="e", iterations=4))


def same(M1, M2):
    return GraphMatcher(to_graph(M1), to_graph(M2), node_match=lambda a, b: a["lab"] == b["lab"],
                        edge_match=lambda a, b: a["e"] == b["e"]).is_isomorphic()


def classes(mats):
    buckets, reps = {}, []
    for M in mats:
        b = buckets.setdefault(key(M), [])
        if not any(same(M, X) for X in b):
            b.append(M); reps.append(M)
    return reps


def parse(w):
    return [[int(ch) for ch in r] for r in w]


nodes = {}
for line in open(nodes_fn):
    w = line.split()
    if w and w[0] == "NODE":
        nodes.setdefault(int(w[1]), []).append(parse(w[2:]))

all_ok = True
print("rows  enumA_nodes  enumA_nodes_kept  enumA_classes  isoA_classes  same_classes")
for k in range(1, NN + 1):
    fn = os.path.join(isodir, f"isoA_{NN}_{K}_{H}_{L}_level{k}.txt")
    if not os.path.exists(fn) and k not in nodes:
        break
    iso = [parse(l.split()) for l in open(fn) if l.strip() and not l.startswith("END")] if os.path.exists(fn) else []
    kept = [M for M in nodes.get(k, []) if columns_ok(M)]
    E = classes(kept)
    # every enumA class is an isoA class and vice versa (the isoA list has no repeats)
    match = len(E) == len(iso) and all(any(same(M, X) for X in iso) for M in E)
    all_ok &= match
    print(f"{k:4d}  {len(nodes.get(k, [])):11d}  {len(kept):16d}  {len(E):13d}  {len(iso):12d}  {match}")
    if not iso and not E:
        break
print("all stages agree:", all_ok)
