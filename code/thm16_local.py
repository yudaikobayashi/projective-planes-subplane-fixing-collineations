"""thm16_local.py -- local configurations in the proof of Theorem 1.6 (paper, Section 5, Lemmas 5.3-5.6).

Setting: lam = 2m+6, v = 4m+7, every row and column of type X = (m+2, 2^2, 1^(2m+1)) or Y = (m+1, 2^(m+3)),
normal form A = D + B (D_ii = m+2 for X, m+1 for Y; B in {0,1,2}, zero diagonal; an entry 1 only in an X row
and an X column).  An "arrow" u -> w means B_uw = 2.

Model (CP-SAT, an exact integer model of a necessary condition): a few special indices S with fixed types.
The rows and columns of S are complete: every other index l is described only by its "profile"
(type of l, B_il and B_li for all i in S), and the variables are the numbers N_profile of indices with each
profile.  Imposed: the entry restrictions above, the type of every row and column of S, at most 2 (X) or
m+3 (Y) entries 2 in every other row and column, D_i B_li + D_l B_il <= lam, and the exact row and column
inner products lam for every pair in S (these are linear in the N_profile).  Nothing from the proof
(twins, Lemmas 5.3-5.6) is put into the model.

Checks (expected result in brackets; INF = no solution, FEAS = a solution exists):
  T_ctrl   path u -> c -> c' in X only                                         [FEAS]  positive control
  T_negG   ... and B_uc' + B_c'u >= 1            (Lemma 5.3: u, c' are twins)    [INF]
  T_negS   ... and |R_u cap R_c'| != 2m+2         (Lemma 5.3)                   [INF]
  T_neg2a  ... and c' has no 2 in a column where u has 2, other than c          [INF]
  T_neg2b  ... and c' has a 2 in a column where u is 0                          [INF]
  T2       u -> c, u -> c2, c -> c', c2 -> c2' all X                 (Lemma 5.4) [INF]
  T2_ctrl  the same without c2 -> c2'                                           [FEAS]  positive control
  T3_negX  path u -> c -> c', X row r -> c', c' -> e (e X)           (Lemma 5.5) [INF]
  T3_negX4 the same without e (4 indices; Lemma 5.4 needs the row of e)         [FEAS]  shows e is needed
  T3_negY  path u -> c -> c', Y row r -> c', not r -> u              (Lemma 5.5) [INF]
  T3_ctrl  path u -> c -> c', Y row r -> c' and r -> u                         [FEAS]  positive control
  Q        path u -> c -> c', Y rows r -> c', s -> c                 (Lemma 5.6) [INF]
  Q_ctrl1  without s                                                            [FEAS]  positive control
  Q_ctrl2  with s but not s -> c                                                [FEAS]  positive control
  Pt_negG  path c' -> c -> u (transposed) and B_uc' + B_c'u >= 1   (Lemma 5.3, A^T) [INF]
  NoPath4  path f -> u -> c -> c' in X alone                                    [FEAS]  (Corollary 5.7 needs r, s)
Usage: python thm16_local.py full m1 m2 ...       all checks (expected as above; needs m >= 7)
       python thm16_local.py threshold m1 m2 ... T_ctrl, T_negG, T_negS, Q only; for m = 5, 6 T_negG and
                                                  T_negS are expected FEAS (so "m >= 7" in Lemma 5.3 is sharp)
Requires ortools (CP-SAT).  Each check takes seconds, the 5-index ones up to about a minute.
"""
import itertools
import sys
import time
from ortools.sat.python import cp_model
try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # idle priority
except Exception:
    pass


def build(m, S, arrows=(), extra=None):
    v, lam = 4*m + 7, 2*m + 6
    names = list(S)
    s = len(names)
    I = {nm: k for k, nm in enumerate(names)}
    T = [S[nm] for nm in names]
    D = lambda t: m + 1 if t == 'Y' else m + 2
    md = cp_model.CpModel()
    B = {}
    for i in range(s):
        for j in range(s):
            if i == j:
                B[(i, j)] = 0
                continue
            dom = [0, 1, 2] if (T[i] == 'X' and T[j] == 'X') else [0, 2]
            B[(i, j)] = md.NewIntVarFromDomain(cp_model.Domain.FromValues(dom), f"B{i}_{j}")
    for i in range(s):
        for j in range(i + 1, s):
            md.Add(D(T[i])*B[(j, i)] + D(T[j])*B[(i, j)] <= lam)
    tw = {k: md.NewBoolVar("") for k in B if not isinstance(B[k], int)}
    on = {k: md.NewBoolVar("") for k in B if not isinstance(B[k], int)}
    for k in tw:
        md.Add(B[k] == 2).OnlyEnforceIf(tw[k])
        md.Add(B[k] != 2).OnlyEnforceIf(tw[k].Not())
        md.Add(B[k] == 1).OnlyEnforceIf(on[k])
        md.Add(B[k] != 1).OnlyEnforceIf(on[k].Not())
    TW = lambda i, j: 0 if i == j else tw[(i, j)]
    ON = lambda i, j: 0 if i == j else on[(i, j)]
    # profiles of the other indices
    profs = []
    for ty in ('X', 'Y'):
        opts = []
        for i in range(s):
            o = []
            for a in (0, 1, 2):          # a = B[i][l]
                for b in (0, 1, 2):      # b = B[l][i]
                    if a == 1 and (T[i] == 'Y' or ty == 'Y'):
                        continue
                    if b == 1 and (T[i] == 'Y' or ty == 'Y'):
                        continue
                    if D(T[i])*b + D(ty)*a > lam:
                        continue
                    o.append((a, b))
            opts.append(o)
        cap = 2 if ty == 'X' else m + 3
        for combo in itertools.product(*opts):
            if sum(a == 2 for a, b in combo) > cap or sum(b == 2 for a, b in combo) > cap:
                continue
            profs.append((ty, combo))
    N = [md.NewIntVar(0, v - s, f"N{k}") for k in range(len(profs))]
    md.Add(sum(N) == v - s)

    def cnt(pred):
        return sum(N[k] for k, p in enumerate(profs) if pred(p))
    for i in range(s):
        need2 = 2 if T[i] == 'X' else m + 3
        need1 = 2*m + 1 if T[i] == 'X' else 0
        md.Add(sum(TW(i, j) for j in range(s)) + cnt(lambda p: p[1][i][0] == 2) == need2)   # row i
        md.Add(sum(ON(i, j) for j in range(s)) + cnt(lambda p: p[1][i][0] == 1) == need1)
        md.Add(sum(TW(j, i) for j in range(s)) + cnt(lambda p: p[1][i][1] == 2) == need2)   # column i
        md.Add(sum(ON(j, i) for j in range(s)) + cnt(lambda p: p[1][i][1] == 1) == need1)

    def mul(x, y):
        if isinstance(x, int) or isinstance(y, int):
            return 0
        z = md.NewIntVar(0, 4, "")
        md.AddMultiplicationEquality(z, [x, y])
        return z
    for i in range(s):
        for j in range(i + 1, s):
            inner_r = sum(mul(B[(i, k)], B[(j, k)]) for k in range(s))
            inner_c = sum(mul(B[(k, i)], B[(k, j)]) for k in range(s))
            pr = sum(N[k]*(p[1][i][0]*p[1][j][0]) for k, p in enumerate(profs) if p[1][i][0]*p[1][j][0])
            pc = sum(N[k]*(p[1][i][1]*p[1][j][1]) for k, p in enumerate(profs) if p[1][i][1]*p[1][j][1])
            md.Add(D(T[i])*B[(j, i)] + D(T[j])*B[(i, j)] + inner_r + pr == lam)   # (A A^T)_ij
            md.Add(D(T[i])*B[(i, j)] + D(T[j])*B[(j, i)] + inner_c + pc == lam)   # (A^T A)_ij
    for a, b in arrows:
        md.Add(B[(I[a], I[b])] == 2)
    ctx = dict(md=md, B=B, N=N, profs=profs, I=I, T=T, s=s, m=m, cnt=cnt, TW=TW, ON=ON)
    if extra:
        extra(ctx)
    return md, ctx


def nzb(c, i, j):
    md, B = c['md'], c['B']
    if i == j:
        return 0
    z = md.NewBoolVar("")
    md.Add(B[(i, j)] != 0).OnlyEnforceIf(z)
    md.Add(B[(i, j)] == 0).OnlyEnforceIf(z.Not())
    return z


def neg_G(c):
    u, cp = c['I']['u'], c['I']['cp']
    c['md'].Add(c['B'][(u, cp)] + c['B'][(cp, u)] >= 1)


def neg_inter(c):
    u, cp, s, md, m = c['I']['u'], c['I']['cp'], c['s'], c['md'], c['m']
    ex = []
    for k in range(s):
        a, b = nzb(c, u, k), nzb(c, cp, k)
        if isinstance(a, int) or isinstance(b, int):
            continue
        z = md.NewBoolVar("")
        md.AddMultiplicationEquality(z, [a, b])
        ex.append(z)
    md.Add(sum(ex) + c['cnt'](lambda p: p[1][u][0] != 0 and p[1][cp][0] != 0) != 2*m + 2)


def neg_share2(c):
    u, cp, cc, s, md = c['I']['u'], c['I']['cp'], c['I']['c'], c['s'], c['md']
    for k in range(s):
        if k == cc:
            continue
        a, b = c['TW'](u, k), c['TW'](cp, k)
        if isinstance(a, int) or isinstance(b, int):
            continue
        md.AddBoolOr([a.Not(), b.Not()])
    md.Add(c['cnt'](lambda p: p[1][u][0] == 2 and p[1][cp][0] == 2) == 0)


def neg_other2(c):
    u, cp, s, md = c['I']['u'], c['I']['cp'], c['s'], c['md']
    ex = []
    for k in range(s):
        t = c['TW'](cp, k)
        zu = nzb(c, u, k)
        if isinstance(t, int):
            continue
        z = md.NewBoolVar("")
        md.AddImplication(z, t)
        if not isinstance(zu, int):
            md.AddImplication(z, zu.Not())
        ex.append(z)
    md.Add(sum(ex) + c['cnt'](lambda p: p[1][cp][0] == 2 and p[1][u][0] == 0) >= 1)


def notarrow(a, b):
    return lambda c: c['md'].Add(c['B'][(c['I'][a], c['I'][b])] != 2)


X, Y = 'X', 'Y'
P = [('u', 'c'), ('c', 'cp')]
CHECKS = {
    'T_ctrl':   (dict(u=X, c=X, cp=X), P, None, 'FEAS'),
    'T_negG':   (dict(u=X, c=X, cp=X), P, neg_G, 'INF'),
    'T_negS':   (dict(u=X, c=X, cp=X), P, neg_inter, 'INF'),
    'T_neg2a':  (dict(u=X, c=X, cp=X), P, neg_share2, 'INF'),
    'T_neg2b':  (dict(u=X, c=X, cp=X), P, neg_other2, 'INF'),
    'T2':       (dict(u=X, c=X, c2=X, cp=X, c2p=X), [('u', 'c'), ('u', 'c2'), ('c', 'cp'), ('c2', 'c2p')], None, 'INF'),
    'T2_ctrl':  (dict(u=X, c=X, c2=X, cp=X, c2p=X), [('u', 'c'), ('u', 'c2'), ('c', 'cp')], None, 'FEAS'),
    'T3_negX':  (dict(u=X, c=X, cp=X, r=X, e=X), P + [('r', 'cp'), ('cp', 'e')], None, 'INF'),
    'T3_negX4': (dict(u=X, c=X, cp=X, r=X), P + [('r', 'cp')], None, 'FEAS'),
    'T3_negY':  (dict(u=X, c=X, cp=X, r=Y), P + [('r', 'cp')], notarrow('r', 'u'), 'INF'),
    'T3_ctrl':  (dict(u=X, c=X, cp=X, r=Y), P + [('r', 'cp'), ('r', 'u')], None, 'FEAS'),
    'Q':        (dict(u=X, c=X, cp=X, r=Y, s=Y), P + [('r', 'cp'), ('s', 'c')], None, 'INF'),
    'Q_ctrl1':  (dict(u=X, c=X, cp=X, r=Y), P + [('r', 'cp')], None, 'FEAS'),
    'Q_ctrl2':  (dict(u=X, c=X, cp=X, r=Y, s=Y), P + [('r', 'cp')], notarrow('s', 'c'), 'FEAS'),
    'Pt_negG':  (dict(u=X, c=X, cp=X), [('cp', 'c'), ('c', 'u')], neg_G, 'INF'),
    'NoPath4':  (dict(f=X, u=X, c=X, cp=X), [('f', 'u'), ('u', 'c'), ('c', 'cp')], None, 'FEAS'),
}
THRESH = ['T_ctrl', 'T_negG', 'T_negS', 'Q']


def run(m, name, tl=900.0):
    S, arr, ex, _ = CHECKS[name]
    md, _ = build(m, S, arr, ex)
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 2
    sv.parameters.max_time_in_seconds = tl
    t0 = time.time()
    st = sv.StatusName(sv.Solve(md))
    print(f"   [{name} m={m}: {time.time() - t0:.1f} s]", file=sys.stderr, flush=True)
    return {'OPTIMAL': 'FEAS', 'FEASIBLE': 'FEAS', 'INFEASIBLE': 'INF'}.get(st, st)


mode, ms = sys.argv[1], [int(a) for a in sys.argv[2:]]
allok = True
for m in ms:
    for name in (CHECKS if mode == 'full' else THRESH):
        exp = CHECKS[name][3]
        if mode == 'threshold' and m < 7 and name in ('T_negG', 'T_negS'):
            exp = 'FEAS'
        got = run(m, name)
        ok = got == exp
        allok &= ok
        print(f"m={m:2d} {name:9s} expected {exp:4s} got {got:4s} {'ok' if ok else 'MISMATCH'}", flush=True)
print("all as expected:", allok)
