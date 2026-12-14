"""thm17_allY_sharp.py -- all rows of type Y below the range of Lemma 6.12(a)-(c) (paper, Section 6.5).

Setting (Lemma 6.9): j = 2h even, m odd, mu = (m+1+j)/2, T an oriented graph on v = 8mu-1-4h vertices with
T T^t = T^t T = mu I + mu J - (mu-h) S.  For a vertex i, R = R_i (|R| = 4mu-2-4h) and G_i = G_T[R_i];
eps = 2 sqrt(q) - 2(mu-h) - 1, q = (mu-h)^2 + mu, theta = 2 + eps.  All decisions use a rational upper
bound eps_U >= eps (integer square roots), which is safe: every criterion below is of the form
"some graph has least eigenvalue < -(2+eps_U)" or "second eigenvalue > 1+eps_U".

For 2 <= h <= 20 and 3h < mu < mu_end(h) (mu_end = 14, 18, 6h for h = 2, 3, >= 4; from mu_end on,
Lemma 6.12(a)-(c) applies) the script decides the hypotheses of Proposition 6.27:
  (H0) 1 + eps < sqrt(2), mu > 3h (so mu >= 2h+1, as Step 2 of Lemma 6.11 needs);
  (H1) G_i is bipartite: either (i) of Lemma 6.11 (mu > 5h and eps < 2cos(2pi/7) - 1), or
       B(|R|) >= n1 (Lemma 6.25 gives alpha(G_i) >= B(|R|)) and the two eigenvalue conditions (2v), (3v) of
       Lemma 6.26 hold for every n with max(n1, ceil(|R|/3)) <= n <= |R|;
  (H2) Step 1: every configuration (a, b, k2, iota, h_P, h_Q) in the proof of Proposition 6.27 violates (C2_h)
       (Lemma 6.24).
Here tau(n) is the least tau >= 1 with chi(tau+2) > 0 and chi(s-2) > 0, s = n+1 (generalised clique lemma,
Lemma 6.23), and n1 is the least n0 such that every n >= n0 has tau(n) finite, n >= 2 tau(n) + 1 and
n - tau(n) >= 3.  B(R) = min over Delta of max(Delta, 2 + ceil((R - 3 Delta + 1)/2)) (and ceil(R/2) for Delta <= 1).
mu0(h) is the least mu0 such that every mu0 <= mu < mu_end(h) passes; the script prints why mu0 - 1 fails.

Eigenvalue tests are exact: a graph whose vertex set is split into cells (cliques or single vertices) with
complete or empty joins has least eigenvalue < -theta iff the symmetric matrix P + theta*D (P_pq = |p||q| for
joined cells, |p|(|p|-1) on the diagonal, D = diag(|p|)) has a negative principal minor (the other
eigenvalues are -1).  Step 1 minimises a convex quadratic in the number of edges exactly with Fractions;
a floating-point evaluation with relative margin 1e-9 is used first and only borderline cases are redone
exactly.

Controls:
  - the closed form chi(-theta) > 0 of the clique lemma against the exact minor test (K_s plus one vertex);
  - Lemma 6.25 on all triangle-free graphs without an induced 2P3 on at most 7 vertices (labelled), on the
    Petersen graph and on the Clebsch graph (equality alpha = B = 5);
  - (C2_h) and the identities behind it at every vertex of the three known all-Y examples
    (j, m) = (2, 3) on Z_19, (8, 3) on Z_31 and (6, 3) on Z_3^3 (all with mu <= 3h, so G_i has triangles
    and Lemmas 6.25, 6.26 do not apply; no contradiction is claimed there).
Expected (paper, Proposition 6.27):
  mu0(h) = 13, 16, 21, 26, 30, 34, 37, 41, 44, 48, 51, 55, 58, 62, 65, 69, 72, 76, 79 for h = 2, ..., 20,
  that is odd m >= 21, 25, 33, 41, 47, 53, 57, 63, 67, 73, 77, 83, 87, 93, 97, 103, 107, 113, 117 (j = 4, ..., 40);
  with the arguments 2 40 (run.sh, version 8) also mu0(h) = 83, 86, 89, 93, 96, 100, 103, 107, 110, 114, 117, 120,
  124, 127, 131, 134, 138, 141, 144, 148 for h = 21, ..., 40, that is odd m >= 123, 127, ..., 215 (j = 42, ..., 80);
  at mu0 - 1 condition (H1) fails for every 3 <= h <= 40.
Usage: python thm17_allY_sharp.py [h0 h1]     (default 2 20; about a minute for h <= 20 and eight minutes for
       h <= 40, one core)
"""
import sys
from fractions import Fraction as F
from math import isqrt
from itertools import combinations


def set_idle():
    """Idle priority on Windows (0x40); report on stderr."""
    try:
        import ctypes
        from ctypes import wintypes
        k = ctypes.WinDLL("kernel32")
        k.GetCurrentProcess.restype = wintypes.HANDLE
        k.SetPriorityClass.argtypes = [wintypes.HANDLE, wintypes.DWORD]
        k.GetPriorityClass.argtypes = [wintypes.HANDLE]
        k.GetPriorityClass.restype = wintypes.DWORD
        hp = k.GetCurrentProcess()
        k.SetPriorityClass(hp, 0x40)
        print(f"[priority class {k.GetPriorityClass(hp):#x}]", file=sys.stderr, flush=True)
    except Exception:
        pass


INF = 10 ** 9
SC = 10 ** 15


def eps_bounds(h, mu):
    """rational lower and upper bounds for eps = 2 sqrt(q) - 2(mu-h) - 1"""
    c = mu - h
    q = c * c + mu
    r = isqrt(q * SC * SC)
    lo = F(r, SC)
    hi = lo if r * r == q * SC * SC else F(r + 1, SC)
    return 2 * lo - 2 * c - 1, 2 * hi - 2 * c - 1


# gamma = cos(2 pi / 7) is the root of 8x^3 + 4x^2 - 4x - 1 in (0.62, 0.63); bracket it by bisection.
def _gamma():
    cub = lambda x: 8 * x ** 3 + 4 * x ** 2 - 4 * x - 1
    lo, hi = F(62, 100), F(63, 100)
    assert cub(lo) < 0 < cub(hi)
    for _ in range(90):
        mid = (lo + hi) / 2
        if cub(mid) < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


G_LO, G_HI = _gamma()
SQ2_HI = F(isqrt(2 * SC * SC) + 1, SC)


def chi(t, s, e):
    """chi(-theta) for K_s plus one vertex joined to t vertices of it (Lemma 5.17)"""
    al = 1 + e
    th = 2 + e
    return t * (al + s - t) - th * al * (al + s)


def tau_of(n, e):
    s = n + 1
    if s - 2 < 3 or chi(s - 2, s, e) <= 0:
        return INF
    for tau in range(1, s - 3):
        if chi(tau + 2, s, e) > 0:
            return tau
    return INF


def good(n, e):
    t = tau_of(n, e)
    return t < INF and n >= 2 * t + 1 and n - t >= 3


def n1_of(R, e):
    n = R + 1
    for k in range(R, 0, -1):
        if good(k, e):
            n = k
        else:
            break
    return n


def ceil_div(a, b):
    return -((-a) // b)


def B_of(R):
    """the bound of Lemma 6.25: min over Delta of the guaranteed independence number"""
    best = ceil_div(R, 2)
    for D in range(2, R + 1):
        best = min(best, max(D, 2 + max(0, ceil_div(R - 3 * D + 1, 2))))
    return best


# ---------- exact least-eigenvalue test for cell graphs ----------
def det(M):
    M = [row[:] for row in M]
    n = len(M)
    d = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                for k in range(c, n):
                    M[r][k] -= f * M[c][k]
    return d


def eig_below(sizes, adj, th):
    """True iff the cell graph has least eigenvalue < -th (th > 1)"""
    idx = [p for p in range(len(sizes)) if sizes[p] > 0]
    k = len(idx)
    M = [[F(0)] * k for _ in range(k)]
    for a, p in enumerate(idx):
        for b, q in enumerate(idx):
            if p == q:
                M[a][b] = F(sizes[p] * (sizes[p] - 1)) + th * sizes[p]
            else:
                M[a][b] = F(adj[p][q] * sizes[p] * sizes[q])
    for r in range(1, k + 1):
        for S in combinations(range(k), r):
            if det([[M[i][j] for j in S] for i in S]) < 0:
                return True
    return False


# (2v): cells a, l, z, A' (t-1 vertices, contains i), B (s-t vertices); graph N on {i} u Z u {a, l}.
ADJ2 = [[0, 0, 1, 1, 0], [0, 0, 0, 1, 1], [1, 0, 0, 1, 1], [1, 1, 1, 1, 1], [0, 1, 1, 1, 1]]
# (3v): cells a, b, l, z, i, V = Z - z (n-1 vertices); graph N on {i} u Z u {a, b, l}.
ADJ3 = [[0, 1, 0, 1, 1, 0], [1, 0, 1, 0, 1, 0], [0, 1, 0, 0, 1, 1], [1, 0, 0, 0, 1, 1],
        [1, 1, 1, 1, 0, 1], [0, 0, 1, 1, 1, 1]]


def two_v(n, t, th):
    return eig_below([1, 1, 1, t - 1, n + 1 - t], ADJ2, th)


def three_v(n, th):
    return eig_below([1, 1, 1, 1, 1, n - 1], ADJ3, th)


def bipartite_new(h, mu, e):
    """(H1), second alternative: Lemmas 6.25 and 6.26"""
    R = 4 * mu - 2 - 4 * h
    n1 = n1_of(R, e)
    B = B_of(R)
    if B < n1:
        return False, f"B(|R|)={B} < n1={n1}"
    th = 2 + e
    for n in range(max(n1, ceil_div(R, 3)), R + 1):
        tn = tau_of(n, e)
        for t in range(3, tn + 2):
            if not two_v(n, t, th):
                return False, f"(2v) fails at n={n}, t={t}"
        if not three_v(n, th):
            return False, f"(3v) fails at n={n}"
    return True, f"n1={n1}, B={B}"


# ---------- Step 1 ----------
def kstar(e):
    """least k with lambda_2(S(k,k)) = (sqrt(4k+1)-1)/2 > 1+e"""
    k = 1
    while not (4 * k + 1 > (3 + 2 * e) ** 2):
        k += 1
    return k


def quad_min(A, B, C, lo, hi):
    if A > 0:
        x = min(max(-B / (2 * A), lo), hi)
    else:
        x = lo if B >= 0 else hi
    return A * x * x + B * x + C


def c2_min(mu, h, k2, io, a, b, hP, hQ, LP, UP, LQ, UQ, Fr):
    """least value of the right side of (C2_h) over the admissible numbers E0 of edges of H0, or None"""
    lP, lQ = a - hP, b - hQ
    lo, hi = Fr(a + b - 1), Fr(a * b)
    lo = max(lo, Fr(lP + hP * LP))
    hi = min(hi, Fr(lP + hP * UP))
    if hQ > 0:
        lo = max(lo, Fr(lQ + hQ * LQ))
        hi = min(hi, Fr(lQ + hQ * UQ))
    if lo > hi:
        return None
    m2 = 2 * mu
    K0 = k2 + m2 * (1 + h)
    A, B, C = Fr(1) / mu, Fr(2 * K0) / mu, Fr(K0 * K0) / mu      # c^2/mu with c = E0 + K0

    def addsq(acc, w, cst):                                         # + (cst - E0)^2 / (2w)
        return (acc[0] + Fr(1) / (2 * w), acc[1] - Fr(cst) / w, acc[2] + Fr(cst * cst) / (2 * w))
    acc = addsq((A, B, C), hP, m2 * hP + lP)
    if hQ > 0:
        acc = addsq(acc, hQ, m2 * hQ + lQ)
    const = 4 * mu * h * h + Fr((lP + lQ + 2 * k2) * (m2 - 1) ** 2 + io * m2 * m2) / 2
    return quad_min(acc[0], acc[1], acc[2] + const, lo, hi)


def survives(mu, h, k2, io, a, b, hP, hQ, LP, UP, LQ, UQ, two_rho):
    v = c2_min(mu, h, k2, io, a, b, hP, hQ, LP, UP, LQ, UQ, float)
    if v is None:
        return False
    if v > two_rho * (1 + 1e-9):
        return False
    if v < two_rho * (1 - 1e-9):
        return True
    v = c2_min(mu, h, k2, io, a, b, hP, hQ, LP, UP, LQ, UQ, F)
    return v is not None and not (v > two_rho)


def config_survives(mu, h, k2, io, a, b, LP, UP, LQ, UQ, ks, two_rho):
    if a == 1:                                  # h_Q = 0: star with centre in P0
        if LP <= b <= UP and survives(mu, h, k2, io, 1, b, 1, 0, b, b, LQ, UQ, two_rho):
            return ("star", 1, 0)
    if LQ > UQ:
        return None
    # h_P = h_Q = 1: double star S(b-1, a-1); contains an induced S(a-1, a-1)
    if a >= 2 and LP <= b <= UP and LQ <= a <= UQ and a - 1 < ks:
        if survives(mu, h, k2, io, a, b, 1, 1, b, b, a, a, two_rho):
            return ("double star", 1, 1)
    if 1 >= 2 * LQ - a:                          # h_P = 1, h_Q >= 2
        for hQ in range(2, b + 1):
            if (a - 1) * (hQ - 1) > hQ * (a - LQ):
                continue
            if survives(mu, h, k2, io, a, b, 1, hQ, LP, UP, LQ, UQ, two_rho):
                return ("h_P=1", 1, hQ)
    if 1 >= 2 * LP - b:                          # h_P >= 2, h_Q = 1
        for hP in range(2, a + 1):
            if (b - 1) * (hP - 1) > hP * (b - LP):
                continue
            if survives(mu, h, k2, io, a, b, hP, 1, LP, UP, LQ, UQ, two_rho):
                return ("h_Q=1", hP, 1)
    for hP in range(2, a + 1):                   # h_P, h_Q >= 2
        lP = a - hP
        if hP < 2 * LQ - a:
            continue
        for hQ in range(max(2, 2 * LP - b), b + 1):
            lQ = b - hQ
            if lP * (hQ - 1) > hQ * (a - LQ) or lQ * (hP - 1) > hP * (b - LP):
                continue
            if survives(mu, h, k2, io, a, b, hP, hQ, LP, UP, LQ, UQ, two_rho):
                return ("h_P,h_Q>=2", hP, hQ)
    return None


def step1(h, mu, e):
    R = 4 * mu - 2 - 4 * h
    taus = [tau_of(n, e) for n in range(R + 3)]
    two_rho = 2 * (4 * mu ** 3 + 2 * mu ** 2 - 4 * mu * h * (mu - h))
    ks = kstar(e)
    zmin = next(n for n in range(len(taus)) if all(taus[k] < INF for k in range(n, len(taus))))
    Kmax = max([zmin] + [t for t in taus if t < INF])
    for k2 in range(0, R // 2 + 1):
        for io in range(0, R - 2 * k2 + 1):
            if k2 + io > Kmax:
                break
            kap = k2 + io
            ab = R - 2 * k2 - io
            for a in range(1, ab // 2 + 1):
                b = ab - a
                if a + b < 3:
                    continue
                tP, tQ = taus[a + kap], taus[b + kap]
                LP = 2 if tQ >= INF else max(2, b + kap - tQ)
                UP = min(b, 2 * mu)
                LQ = 2 if tP >= INF else max(2, a + kap - tP)
                UQ = min(a, 2 * mu)
                if LP > UP:
                    continue
                res = config_survives(mu, h, k2, io, a, b, LP, UP, LQ, UQ, ks, two_rho)
                if res is not None:
                    return dict(a=a, b=b, k2=k2, iota=io, case=res)
    return None


def paper_bipartite(h, mu):
    lo, hi = eps_bounds(h, mu)
    if not mu > 5 * h:
        return False
    if hi < 2 * G_LO - 1:
        return True
    if lo > 2 * G_HI - 1:
        return False
    raise RuntimeError("undecided comparison with 2cos(2pi/7)-1", h, mu)


def allY_ok(h, mu):
    e = eps_bounds(h, mu)[1]
    if not (mu > 3 * h and 1 + e < SQ2_HI - F(1, SC)):
        return False, "H0 (mu <= 3h or 1+eps >= sqrt 2)"
    if paper_bipartite(h, mu):
        route = "bipartite by Lemma 6.10(b) (mu > 5h)"
    else:
        ok, why = bipartite_new(h, mu, e)
        if not ok:
            return False, "H1: " + why
        route = "bipartite by Lemmas 6.25, 6.26 (" + why + ")"
    s = step1(h, mu, e)
    if s is not None:
        return False, f"H2: configuration survives {s}"
    return True, route


def mu_end(h):
    return {2: 14, 3: 18}.get(h, 6 * h)


def mu0(h, verbose=True):
    last = None
    res = {}
    for mu in range(mu_end(h) - 1, 3 * h, -1):
        ok, why = allY_ok(h, mu)
        res[mu] = (ok, why)
        if not ok:
            last = mu
            break
    m0 = (last + 1) if last is not None else 3 * h + 1
    if verbose:
        j = 2 * h
        print(f"h={h:2d} j={j:2d}: mu0 = {m0:3d} (odd m >= {2*m0-1-j:3d}); range checked mu0..{mu_end(h)-1}", flush=True)
        if m0 in res:
            print(f"      at mu0: {res[m0][1]}", flush=True)
        if last is not None:
            print(f"      fails at mu0-1 = {last}: {res[last][1]}", flush=True)
    return m0


# ---------- controls ----------
def control_clique_formula():
    bad = 0
    tot = 0
    for e in (F(0), F(1, 20), F(1, 10), F(1, 5), F(1, 4), F(3, 10)):
        th = 2 + e
        for s in range(4, 31):
            for t in range(1, s + 1):
                tot += 1
                # cells: r, the t neighbours of r in K_s, the s-t others
                ex = eig_below([1, t, s - t], [[0, 1, 0], [1, 1, 1], [0, 1, 1]], th)
                if ex != (chi(t, s, e) > 0):
                    bad += 1
    print(f"   clique-lemma closed form vs exact minor test: {tot} cases, {bad} mismatches")


def graph_alpha(n, adj):
    best = 0
    for S in range(1 << n):
        ok = True
        bits = [v for v in range(n) if S >> v & 1]
        if len(bits) <= best:
            continue
        for x in bits:
            if adj[x] & S:
                ok = False
                break
        if ok:
            best = len(bits)
    return best


def has_triangle(n, adj):
    return any(adj[x] >> y & 1 and adj[x] & adj[y] for x in range(n) for y in range(x + 1, n))


def has_induced_2p3(n, adj):
    paths = []
    for w in range(n):
        nb = [x for x in range(n) if adj[w] >> x & 1]
        for x, y in combinations(nb, 2):
            if not adj[x] >> y & 1:
                paths.append((x, w, y))
    for P in paths:
        for Q in paths:
            if set(P) & set(Q):
                continue
            if all(not adj[p] >> q & 1 for p in P for q in Q):
                return True
    return False


def control_lemma_alpha():
    # labelled triangle-free graphs without induced 2P3, by adding one vertex at a time (both properties are hereditary)
    level = [[]]
    viol = eq = tot = 0
    for n in range(1, 8):
        new = []
        for adj in level:
            for mask in range(1 << (n - 1)):
                a2 = [adj[x] | ((mask >> x & 1) << (n - 1)) for x in range(n - 1)] + [mask]
                if any(mask >> x & 1 and mask & a2[x] for x in range(n - 1)):
                    continue                                  # triangle through the new vertex
                if has_induced_2p3(n, a2):
                    continue
                new.append(a2)
        level = new
        for adj in level:
            tot += 1
            al = graph_alpha(n, adj)
            b = B_of_graph(n, adj)
            viol += al < b
            eq += al == b
        print(f"   n={n}: {len(level)} labelled triangle-free graphs without induced 2P3", flush=True)
    print(f"   Lemma 6.25 on them: {tot} graphs, {viol} violations, {eq} with equality")
    # Petersen and Clebsch
    pet = [0] * 10
    E = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
    for x, y in E:
        pet[x] |= 1 << y
        pet[y] |= 1 << x
    cl = [0] * 16
    for x in range(16):
        for y in range(16):
            d = bin(x ^ y).count("1")
            if d in (1, 4):
                cl[x] |= 1 << y
    for name, n, adj in (("Petersen", 10, pet), ("Clebsch", 16, cl)):
        print(f"   {name}: triangle-free {not has_triangle(n, adj)}, induced 2P3 {has_induced_2p3(n, adj)}, "
              f"alpha = {graph_alpha(n, adj)}, bound = {B_of_graph(n, adj)}")


def B_of_graph(n, adj):
    D = max(bin(a).count("1") for a in adj) if n else 0
    if D <= 1:
        return ceil_div(n, 2)
    return max(D, 2 + max(0, ceil_div(n - 3 * D + 1, 2)))


def control_examples():
    """(C2_h) and its ingredients at every vertex of the three known all-Y examples"""
    from itertools import product
    exs = []
    # (j, m) = (2, 3): circulant on Z_19; (8, 3): circulant on Z_31
    for (j, m, v, D) in ((2, 3, 19, {8, 10, 12, 13, 15, 18}), (8, 3, 31, {1, 3, 5, 8, 9, 11, 13, 14, 15, 24, 25, 27})):
        V = list(range(v))
        exs.append((j, m, V, lambda x, y, D=D, v=v: ((y - x) % v) in D))
    # (6, 3): Cayley digraph on Z_3^3
    D3 = {(0, 1, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 2, 1), (2, 1, 0), (2, 1, 1), (2, 2, 1)}
    V3 = list(product(range(3), repeat=3))
    exs.append((6, 3, V3, lambda x, y: tuple((b - a) % 3 for a, b in zip(x, y)) in D3))
    for j, m, V, arc in exs:
        h = j // 2
        mu = (m + 1 + j) // 2
        n = len(V)
        T = [[1 if arc(V[a], V[b]) else 0 for b in range(n)] for a in range(n)]
        S = [[T[a][b] + T[b][a] for b in range(n)] for a in range(n)]
        TT = [[sum(T[a][c] * T[b][c] for c in range(n)) for b in range(n)] for a in range(n)]
        TtT = [[sum(T[c][a] * T[c][b] for c in range(n)) for b in range(n)] for a in range(n)]
        want = lambda a, b: (2 * mu if a == b else (h if S[a][b] else mu))
        ok_T = all(TT[a][b] == want(a, b) == TtT[a][b] for a in range(n) for b in range(n)) and n == 8 * mu - 1 - 4 * h
        T2 = [[sum(T[a][c] * T[c][b] for c in range(n)) for b in range(n)] for a in range(n)]
        rho = 4 * mu ** 3 + 2 * mu ** 2 - 4 * mu * h * (mu - h)
        ok_all = True
        slack = []
        tri = 0
        for i in range(n):
            O = [x for x in range(n) if T[i][x]]
            I = [x for x in range(n) if T[x][i]]
            R = [x for x in range(n) if x != i and not S[i][x]]
            row = sum(T2[i][x] ** 2 for x in range(n))
            col = sum(T2[x][i] ** 2 for x in range(n))
            c = sum(T[o][x] for o in O for x in I)
            EG = sum(S[r][s] for r in R for s in R) // 2
            deg = {r: sum(S[r][s] for s in R) for r in R}
            ok = (row == rho == col and len(R) == 4 * mu - 2 - 4 * h and c == EG + 2 * mu * (1 + h)
                  and all(deg[r] == 2 * mu - T2[i][r] - T2[r][i] for r in R))
            rhs = 4 * mu * h * h + F(c * c, mu) + F(sum((2 * mu - deg[r]) ** 2 for r in R), 2)
            ok = ok and 2 * rho >= rhs
            ok_all &= ok
            slack.append(2 * rho - rhs)
            tri += any(S[r][s] and S[s][t] and S[r][t] for r, s, t in combinations(R, 3))
        print(f"   (j,m)=({j},{m}) v={n} mu={mu} h={h}: T T^t = T^t T formula {ok_T}; identities and (C2_h) at every "
              f"vertex {ok_all}, least slack {min(slack)}; G_i with a triangle at {tri}/{n} vertices (mu <= 3h: {mu <= 3*h})")


if __name__ == "__main__":
    set_idle()
    h0, h1 = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (2, 20)
    print(f"gamma = cos(2pi/7) in [{float(G_LO):.12f}, {float(G_HI):.12f}]")
    print("== controls")
    control_clique_formula()
    control_lemma_alpha()
    control_examples()
    print("== mu0(h): all rows Y excluded for mu0(h) <= mu < mu_end(h) (Lemma 6.12 from mu_end on)")
    res = {}
    for h in range(h0, h1 + 1):
        res[h] = mu0(h)
    print("mu0:", [res[h] for h in sorted(res)])
    print("odd m >=:", [2 * res[h] - 1 - 2 * h for h in sorted(res)])
