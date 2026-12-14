"""thm17_xrows.py -- the case "at least one row of type X" in the proof of Theorem 1.7 (paper, Section 6.2),
the parity facts used there, and the list of cases with Bruck-Ryser tests (paper, Section 1).

Setting: k = 2j - 1, v = 4m+3+2j, K = 3m+3+2j, lam = 2m+2+2j, all rows X = (m+2, 2^j, 1^(2m+1)) or
Y = (m+1, 2^(m+1+j)), normal form A = D + B, x X indices and y Y indices, M = m+1+j.
The script checks:

 (A) The final inequality of Lemma 6.7 (sympy):
       (4m+3+2j-y)(2j-1+y) - 4My  ==  4m(2j-1) + (3+2j-y)(2j-1+y) - 4(j+1)y,
     and that it is > 0 for every 0 <= y <= 2j+1 when m >= 5j-1, j >= 2 (exact, 2 <= j <= 300), and for
     j = 1 when m >= 7.  Expected: True, True, True.
 (B) Lemma 6.6 and the count of Lemma 6.7 without the AM-HM step: all data (sizes of classes, s_C, y) that
     satisfy |pi(C)| = |C| + y - 1 - 2j + 2 s_C, s_C + s_D = 2j+1-y, |C| s_C = |D| s_D, |C| = 2j+1-y for an
     unpaired class, and 2E = sum |C| s_C with E = jx - My (+ e, e >= 0 arrows between Y indices if j is
     even).  Expected: such data exist only for j = 1: m = 4; j = 3: m = 2; j = 5: m = 2, 4;
     j = 7: m = 2, 3, 4, 6; and (with e >= 0) j = 2: m <= 3; j = 4: m <= 5 -- all far below 5j-1.
 (C) Lemmas 6.4 and 6.5 as local statements about three X indices: an exact CP-SAT model of three X rows of B
     (the other columns enter only through the number of columns with each pattern of entries in the
     three rows; only row conditions are imposed, no lemma is built in).  Negations:
       a: u~w~z twins but G(u,z) >= 1;  b: u~u' twins, G(u,w) = 2, G(u',w) != 2;
       c: G(u,w') = G(u,w'') = 2, G(w',w'') >= 1;  ctrl: no extra condition (positive control).
     Expected: for j = 3, a and b infeasible from m = 7 on, c from m = 12 on (hand bounds 13, 13, 14);
     for j = 4, a and b from m = 10 on, c from m = 17 on (hand bounds 18, 18, 19); ctrl feasible for every m.
 (D) Positive control for the identity sum_w G(u,w) = 4m+2+2(p(u)+q(u)) and the class structure: the
     matrix (m+2)I + Paley tournament on F_11 (m = 2, j = 0, lam = 2m+2, all rows X): every class is a single
     unpaired index, |C| = 2j+1-y = 1.  Expected: True.
 (E) Parity: an arrow between two Y indices needs 4t = 2j (j even); p = n - m is even for even k.
 (F) Cases of Theorem 1.7 for k = 5, 7, ..., 15: m >= m0 with p prime, Bruck-Ryser for orders n and m, prime
     powers.  Expected first cases with neither order excluded by Bruck-Ryser:
       k = 5: (905, 28, 877), (4361, 64, 4297), (8105, 88, 8017);   (5189, 70, 5119) is trivial (BR(70));
       k = 7: (683, 24, 659), (848, 27, 821), (2507, 48, 2459);
       k = 9: (685, 24, 661), (850, 27, 823), (909, 28, 881);
       k = 11: (1100, 31, 1069); k = 13: (8477, 90, 8387); k = 15: (1696, 39, 1657).
Usage: python thm17_xrows.py [part]     part in ineq, arith, local, paley, parity, cases, all
       (sympy for A, ortools for C; under a minute)
"""
import itertools
import math
import sys
try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # idle priority
except Exception:
    pass


# ---------------- (A) final inequality ----------------
def part_ineq():
    import sympy as sp
    m, j, y = sp.symbols("m j y")
    x = 4 * m + 3 + 2 * j - y
    M = m + 1 + j
    lhs = sp.expand(x * (2 * j - 1 + y) - 4 * M * y)
    rhs = sp.expand(4 * m * (2 * j - 1) + (3 + 2 * j - y) * (2 * j - 1 + y) - 4 * (j + 1) * y)
    print("== (A) identity:", sp.simplify(lhs - rhs) == 0)

    def F(mm, jj, yy):
        return 4 * mm * (2 * jj - 1) + (3 + 2 * jj - yy) * (2 * jj - 1 + yy) - 4 * (jj + 1) * yy
    ok = all(F(mm, jj, yy) > 0 for jj in range(2, 301) for mm in range(5 * jj - 1, 5 * jj + 200)
             for yy in range(0, 2 * jj + 2))
    print("   > 0 for 2 <= j <= 300, 5j-1 <= m < 5j+199, 0 <= y <= 2j+1:", ok)
    ok1 = all(F(mm, 1, yy) > 0 for mm in range(7, 500) for yy in range(0, 4))
    print("   j = 1: > 0 for 7 <= m < 500, 0 <= y <= 3:", ok1)


# ---------------- (B) arithmetic of Lemmas 6.6/6.7 without AM-HM ----------------
def arith_feasible(m, j, yy_arrows_allowed=False):
    v = 4 * m + 3 + 2 * j
    M = m + 1 + j
    sols = []
    for y in range(0, v):
        x = v - y
        sig = 2 * j + 1 - y
        E_lo = j * x - M * y
        if E_lo < 0 and not yy_arrows_allowed:
            continue
        items = []                      # (number of X indices, contribution to 2E)
        if sig >= 1:
            items.append((sig, 0))      # unpaired class
        if sig >= 0:
            for sC in range(0, sig + 1):
                sD = sig - sC
                if sC > 2 * j or sD > 2 * j:
                    continue
                for c in range(1, x + 1):
                    d = c + y - 1 - 2 * j + 2 * sC
                    if d < 1 or c + d > x or c * sC != d * sD:
                        continue
                    items.append((c + d, c * sC + d * sD))
        reach = [set() for _ in range(x + 1)]
        reach[0].add(0)
        for sz in range(x + 1):
            if not reach[sz]:
                continue
            for (a, b) in items:
                if sz + a <= x:
                    for e in reach[sz]:
                        reach[sz + a].add(e + b)
        if yy_arrows_allowed:
            ok = any(e % 2 == 0 and e // 2 >= E_lo for e in reach[x])
        else:
            ok = (2 * E_lo) in reach[x]
        if ok:
            sols.append((x, y))
    return sols


def part_arith():
    print("== (B) arithmetically consistent class data with x >= 1")
    for j in (1, 3, 5, 7):
        feas = [m for m in range(1, 5 * j + 40) if arith_feasible(m, j)]
        print(f"   j={j} (no Y-Y arrows), m in 1..{5*j+39}: {feas}", flush=True)
    for j in (2, 4):
        feas = [m for m in range(1, 5 * j + 40) if arith_feasible(m, j, True)]
        print(f"   j={j} (e >= 0 Y-Y arrows), m in 1..{5*j+39}: {feas}", flush=True)


# ---------------- (C) local CP-SAT models ----------------
def local_model(m, j, which, tl=120):
    from ortools.sat.python import cp_model
    v, lam = 4 * m + 3 + 2 * j, 2 * m + 2 + 2 * j
    md = cp_model.CpModel()
    pats = list(itertools.product(range(3), repeat=3))
    N = {pt: md.NewIntVar(0, v - 3, "") for pt in pats}
    md.Add(sum(N[pt] for pt in pats) == v - 3)
    Bs = [[md.NewIntVar(0, 2, "") if r != c else 0 for c in range(3)] for r in range(3)]
    for r in range(3):
        cnt2 = sum(N[pt] for pt in pats if pt[r] == 2)
        cnt1 = sum(N[pt] for pt in pats if pt[r] == 1)
        b2, b1 = [], []
        for c in range(3):
            if c == r:
                continue
            t2, t1 = md.NewBoolVar(""), md.NewBoolVar("")
            md.Add(Bs[r][c] == 2).OnlyEnforceIf(t2); md.Add(Bs[r][c] != 2).OnlyEnforceIf(t2.Not())
            md.Add(Bs[r][c] == 1).OnlyEnforceIf(t1); md.Add(Bs[r][c] != 1).OnlyEnforceIf(t1.Not())
            b2.append(t2); b1.append(t1)
        md.Add(cnt2 + sum(b2) == j)              # row r of B has j entries 2
        md.Add(cnt1 + sum(b1) == 2 * m + 1)      # and 2m+1 entries 1
    G = {}
    for r in range(3):
        for s in range(r + 1, 3):
            G[(r, s)] = Bs[r][s] + Bs[s][r]
            third = 3 - r - s
            pr = md.NewIntVar(0, 4, "")
            md.AddMultiplicationEquality(pr, [Bs[r][third], Bs[s][third]])
            inner = sum(pt[r] * pt[s] * N[pt] for pt in pats) + pr
            md.Add((m + 2) * G[(r, s)] + inner == lam)   # inner product of rows r, s of A
    g01, g12, g02 = G[(0, 1)], G[(1, 2)], G[(0, 2)]
    if which == "a":
        md.Add(g01 == 0); md.Add(g12 == 0); md.Add(g02 >= 1)
    elif which == "b":
        md.Add(g01 == 0); md.Add(g02 == 2); md.Add(g12 != 2)
    elif which == "c":
        md.Add(g01 == 2); md.Add(g02 == 2); md.Add(g12 >= 1)
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 2
    sv.parameters.max_time_in_seconds = tl
    st = sv.Solve(md)
    return {cp_model.OPTIMAL: "FEAS", cp_model.FEASIBLE: "FEAS", cp_model.INFEASIBLE: "INF"}.get(st, "UNKNOWN")


def part_local():
    print("== (C) local models (three X rows)")
    for j in (3, 4):
        first = {}
        for m in range(2, 5 * j + 4):
            r = {w: local_model(m, j, w) for w in ("a", "b", "c", "ctrl")}
            print(f"   j={j} m={m:2d}: {r}", flush=True)
            for w in ("a", "b", "c"):
                if r[w] == "INF" and w not in first:
                    first[w] = m
                if r[w] != "INF":
                    first.pop(w, None)
            assert r["ctrl"] == "FEAS"
        print(f"   j={j}: infeasible from m = {first}  (hand bounds a, b: 5j-2 = {5*j-2}; c: 5j-1 = {5*j-1})")


# ---------------- (D) Paley control ----------------
def part_paley():
    m, j, q = 2, 0, 11
    sq = {(a * a) % q for a in range(1, q)}
    v = q
    A = [[(m + 2) if a == b else (1 if (b - a) % q in sq else 0) for b in range(v)] for a in range(v)]
    n, lam = (m + 1) * (m + 3), 2 * m + 2
    ok = all(sum(A[a][l] * A[b][l] for l in range(v)) == (n + lam if a == b else lam) for a in range(v) for b in range(v))
    ok &= all(sum(A[l][a] * A[l][b] for l in range(v)) == (n + lam if a == b else lam) for a in range(v) for b in range(v))
    B = [[A[a][b] if a != b else 0 for b in range(v)] for a in range(v)]
    x, y = v, 0
    ident = True
    for u in range(v):
        pu = sum(1 for f in range(v) if B[f][u] == 2)
        qu = sum(1 for f in range(v) if B[u][f] == 2)
        ident &= sum(B[u][w] + B[w][u] for w in range(v) if w != u) == 4 * m + 2 + 2 * (pu + qu)
    twins = [(a, b) for a in range(v) for b in range(a + 1, v) if B[a][b] == 0 and B[b][a] == 0]
    print("== (D) Paley (m=2, j=0): A A^T = A^T A = nI + lam J:", ok, "; identity sum G = 4m+2+2(p+q):", ident,
          "; twins:", len(twins), "(classes are single indices, |C| = 2j+1-y =", 2 * j + 1 - y, ")")


# ---------------- (E) parity ----------------
def part_parity():
    print("== (E) one arrow between Y indices needs 4t = 2j:", {jj: (2 * jj) % 4 == 0 for jj in range(1, 9)})
    print("   p = n - m even for even k (k = 0..12, m = 1..60):",
          all(((m + 2) ** 2 + k - m) % 2 == 0 for k in range(0, 13, 2) for m in range(1, 61)))


# ---------------- (F) cases ----------------
def is_prime(q):
    if q < 2:
        return False
    i = 2
    while i * i <= q:
        if q % i == 0:
            return False
        i += 1
    return True


def is_prime_power(q):
    for r in range(2, q + 1):
        if q % r == 0:
            while q % r == 0:
                q //= r
            return q == 1
    return False


def sum2sq(q):
    return any(math.isqrt(q - a * a) ** 2 == q - a * a for a in range(math.isqrt(q) + 1))


def br_excluded(q):
    return q % 4 in (1, 2) and not sum2sq(q)


def part_cases():
    print("== (F) cases: (n, m, p) with p prime, m >= m0; flags: BR(n) / BR(m) = Bruck-Ryser excludes that order,")
    print("   m pp / n pp = prime power (a plane of that order exists)")
    for k, m0 in ((5, 12), (7, 19), (9, 24), (11, 29), (13, 34), (15, 39)):
        rows, sub = [], []
        for m in range(m0, 200):
            n = (m + 2) ** 2 + k
            p = n - m
            if not is_prime(p):
                continue
            fl = [s for s, c in (("BR(n)", br_excluded(n)), ("BR(m)", br_excluded(m)),
                                 ("m pp", is_prime_power(m)), ("n pp", is_prime_power(n))) if c]
            rows.append(f"({n},{m},{p}){'[' + ','.join(fl) + ']' if fl else ''}")
            if not br_excluded(n) and not br_excluded(m):
                sub.append((n, m, p))
        print(f"   k={k}, m >= {m0}: " + " ".join(rows[:12]))
        print(f"     neither order excluded by Bruck-Ryser: {sub[:4]}")


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    for name, f in (("ineq", part_ineq), ("arith", part_arith), ("paley", part_paley), ("parity", part_parity),
                    ("cases", part_cases), ("local", part_local)):
        if part in (name, "all"):
            f()
