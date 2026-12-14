"""thm17_evenj_exact.py -- Theorem 1.7(c) for k = 3 mod 4 (version 8): the finite steps of Section 6.7 (even j).

Setting as in thm17_evenj_cert.py.  Exact rational arithmetic (fractions) throughout.

 [EV] Even m (Proposition 6.38): for every even j with 4 <= j <= 60, every integer solution (y, m) of the
      tournament equation y^2 - (2m+4j+3) y + 4j^2 + 6j = 0 with 1 <= y <= 2j-2 and m even, m >= max(3j, m_type(j))
      (case E1; for fixed j there are finitely many, and m is not bounded above), and the configuration E2
      (y_P = y_Q = j, n_I = 3, w = 4m) for even m in [max(3j, m_type(j)), 4j+2].
 [OD] Odd m (Proposition 6.39): for every even j with 4 <= j <= 20 and odd m in [max(3j, m_type(j)), 4j+1], every
      integer configuration allowed by Lemma 6.33 and by the counts of Lemma 6.36:
        E1: y_Q = 0, n_I = 0, w_P = 2jx/(4j-y) integral, d = 2M - w_P in [0, y-1], y d even;
        E2: y = 2j, j <= y_P <= 2j-1, 0 <= n_I <= 2j+1, w = 4m+3-n_I, w_P = w y_P/(2j) integral,
            y_Q <= d_P <= y-1, y_P <= d_Q <= y-1, y_P (d_P - y_Q) and y_Q (d_Q - y_P) even;
        E3: 2j+3 <= y <= 4j, 1 <= y_Q <= y_P <= 2j, n_I = 0, w_P from the balance (for y = 4j every w_P with
            w_P >= w_Q), the same conditions on d_P, d_Q.
 The test is that of Lemma 6.20 with the penalty of Lemma 6.37, without the reduction of Lemma 6.34: for both
 sigma and every (a_0, W) of the list of Lemma 6.20 there must be s in {i/60 : 1 <= i <= 480} and b in
 {0, -1/2, -1, -2} (b = 0 if y_Q = 0) with a_0 + s^2/W - 2s + F/w < pen.
 [RG] Control: for even j <= 40 and odd m in [3j, 6j+1], every integer configuration of [OD] lies in the closed
      regions of the certificates of thm17_evenj_cert.py ([B1] y_lo2 < y <= y_max; [B2] 0 <= delta <= dc,
      n_lo <= n_I <= n_hi; [B3] z, Delta >= 0, z + Delta <= 2j-3); and for even j <= 200 every integer solution
      of [EV] E1 satisfies 0 < y <= Y1 (the range of [A1]).  Also printed: how many configurations lie on the
      boundaries n_I = n_hi and z + Delta = 2j-3 (they are covered by the edge certificates).
 [PC] Positive controls: the two known orbit matrices with all rows of type Y and m = 3, (n, m, p) = (40, 3, 37)
      (j = 8, circulant on Z_31) and (36, 3, 33) (j = 6, Cayley digraph on Z_3^3): A A^T = A^T A = nI + lam J,
      <B_r, B_r'> = 2j for one arrow and 2M for none, and the Gram formula
      ||sum_{r in S} B_r||^2 = 4M|S| + 2j (ordered pairs with an arrow) + 2M (ordered pairs without)
      on 300 random subsets S (fixed seed).  They violate the hypotheses (m < 3j, x = 0), so nothing is claimed.
Expected: [EV] 38 E1 solutions (j = 10, 12, 16, ..., 60), all excluded, and every E2 excluded; [OD] every
configuration excluded except (j, m) = (6, 19), E2 with y_P = y_Q = 6, n_I = 13 (w = 66); [RG] 0 out of range;
[PC] all True, 0 mismatches.  Last line "all as expected: True".
Usage: python thm17_evenj_exact.py       (standard library only; about 6 minutes)
"""
import random
import sys
from fractions import Fraction as Fr
from itertools import product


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


MTYPE = {4: 15, 6: 19, 8: 24, 10: 24, 12: 27, 14: 31}


def m_type(j):
    return MTYPE.get(j, max(2 * j + 4, 34))


S_GRID = [Fr(i, 60) for i in range(1, 481)]
B_LIST = [0, Fr(-1, 2), -1, -2]


def parts(j, m, yP, yQ, dP, dQ, w, wP, sig, s, b):
    kap = 2 * j - 1
    th = Fr(kap, m + 2)
    M = m + 1 + j
    dl = yP - yQ
    wQ = w - wP
    F = (kap - th + dl * (wP - wQ) / w) * (1 + s) ** 2 - 2 * sig * dl * (1 + s) * (1 - s)
    t = (1 + s) * wP / w
    if sig == 1:
        bP, SP, SQ = 1 - t, 1 + t, s + (1 + s - t)
    else:
        bP, SP, SQ = s - t, s + t, 1 + (1 + s - t)
    LB = abs(bP) * (M - j) * (yP - b * yQ) - yP * SP - abs(b) * yQ * SQ
    GP = 2 * M * yP * (yP + 1) - 2 * (M - j) * yP * (dP - yQ)
    GQ = 2 * M * yQ * (yQ + 1) - 2 * (M - j) * yQ * (dQ - yP)
    N2 = GP + b * b * GQ + 4 * b * j * yP * yQ
    pen = 4 * LB * LB / ((m + 2) * N2) if LB > 0 and N2 > 0 else 0
    return F, pen


def test(j, m, cfg):
    yP, yQ, dP, dQ, w, wP = [Fr(c) for c in cfg]
    kap = 2 * j - 1
    th = Fr(kap, m + 2)
    phi = lambda c: Fr(c) / (c + th)
    dl = yP - yQ
    bl = [0] if yQ == 0 else B_LIST
    for sig in (1, -1):
        k = kap - sig * dl
        if k <= 0 or k.denominator != 1:
            return False, ('k', sig)
        k = int(k)
        lst = [(1 + th / k, 2 * phi(k))] + [(1 + th / c, (c + k) * phi(c) / c) for c in range(1, k)]
        pre = []
        for s in S_GRID:
            best, Fw = 0, None
            for b in bl:
                F, pen = parts(j, m, yP, yQ, dP, dQ, w, wP, sig, s, b)
                Fw = F / w
                best = max(best, pen)
            pre.append((s, Fw, best))
        for a0, W in lst:
            if not any(a0 + s * s / W - 2 * s + Fw < pen for s, Fw, pen in pre):
                return False, (sig, float(a0), float(W))
    return True, None


def even_configs(j):
    out = []
    c = 4 * j * j + 6 * j
    for y in range(1, 2 * j - 1):
        twom = Fr(c, y) + y - 4 * j - 3
        if twom.denominator != 1 or twom % 2:
            continue
        m = int(twom) // 2
        if m % 2 or m < max(3 * j, m_type(j)):
            continue
        x = 4 * m + 3 + 2 * j - y
        wP = Fr(2 * j * x, 4 * j - y)
        assert 2 * (m + 1 + j) - wP == y - 1
        out.append((m, ('E1', y), (y, 0, y - 1, 0, x, wP)))
    for m in range(max(3 * j, m_type(j)), 4 * j + 3):
        if m % 2 == 0:
            out.append((m, ('E2',), (j, j, 2 * j - 1, 2 * j - 1, 4 * m, 2 * m)))
    return out


def odd_configs(j, m):
    M = m + 1 + j
    out = []
    x0 = 4 * m + 3 + 2 * j
    for y in range(1, 2 * j):                       # E1
        x = x0 - y
        wP = Fr(2 * j * x, 4 * j - y)
        if wP.denominator != 1:
            continue
        d = 2 * M - wP
        if 0 <= d <= y - 1 and (y * d) % 2 == 0:
            out.append((('E1', y), (y, 0, int(d), 0, x, int(wP))))
    y = 2 * j                                       # E2
    for yP in range(j, 2 * j):
        yQ = y - yP
        for nI in range(0, 2 * j + 2):
            w = 4 * m + 3 - nI
            if (w * yP) % (2 * j):
                continue
            wP = w * yP // (2 * j)
            wQ = w - wP
            dP, dQ = 2 * M - wP - nI, 2 * M - wQ - nI
            if not (yQ <= dP <= y - 1 and yP <= dQ <= y - 1):
                continue
            if (yP * (dP - yQ)) % 2 or (yQ * (dQ - yP)) % 2:
                continue
            out.append((('E2', yP, yQ, nI), (yP, yQ, dP, dQ, w, wP)))
    for y in range(2 * j + 3, 4 * j + 1):           # E3
        x = x0 - y
        for yQ in range(1, y // 2 + 1):
            yP = y - yQ
            if yP > 2 * j:
                continue
            if y < 4 * j:
                if (x * (2 * j - yQ)) % (4 * j - y):
                    continue
                wPs = [x * (2 * j - yQ) // (4 * j - y)]
            else:
                wPs = range((x + 1) // 2, x)
            for wP in wPs:
                wQ = x - wP
                dP, dQ = 2 * M - wP, 2 * M - wQ
                if not (yQ <= dP <= y - 1 and yP <= dQ <= y - 1):
                    continue
                if (yP * (dP - yQ)) % 2 or (yQ * (dQ - yP)) % 2:
                    continue
                out.append((('E3', y, yP, yQ, wP), (yP, yQ, dP, dQ, x, wP)))
    return out


RESULTS = []


def sec_EV():
    print("== [EV] even m: E1 solutions for even 4 <= j <= 60, E2 for even m in [max(3j, m_type), 4j+2]", flush=True)
    n_e1 = bad = n = 0
    for j in range(4, 61, 2):
        for m, tag, cfg in even_configs(j):
            ok, info = test(j, m, cfg)
            n += 1
            bad += not ok
            if tag[0] == 'E1':
                n_e1 += 1
            if tag[0] == 'E1' or not ok:
                print(f"   j={j} m={m} {tag}: {'excluded' if ok else 'NOT excluded ' + str(info)}", flush=True)
    print(f"   E1 solutions: {n_e1}; configurations tested: {n}; not excluded: {bad}", flush=True)
    RESULTS.append(("EV", bad == 0 and n_e1 == 38))


def sec_OD():
    print("== [OD] odd m: every configuration for even 4 <= j <= 20, odd m in [max(3j, m_type), 4j+1]", flush=True)
    surv = []
    n = 0
    for j in range(4, 21, 2):
        for m in range(max(3 * j, m_type(j)), 4 * j + 2):
            if m % 2 == 0:
                continue
            cf = odd_configs(j, m)
            bad = []
            for tag, cfg in cf:
                ok, info = test(j, m, cfg)
                n += 1
                if not ok:
                    bad.append(tag)
                    surv.append((j, m, tag, cfg))
            print(f"   j={j} m={m}: {len(cf)} configurations, not excluded: {bad}", flush=True)
    print(f"   configurations tested: {n}; not excluded: {[(j, m, tag) for j, m, tag, _ in surv]}", flush=True)
    for j, m, tag, cfg in surv:
        print(f"   ({j},{m}) {tag}: (y_P, y_Q, d_P, d_Q, w, w_P) = {tuple(int(c) for c in cfg)}", flush=True)
    RESULTS.append(("OD", [(j, m, tag) for j, m, tag, _ in surv] == [(6, 19, ('E2', 6, 6, 13))]))


def sec_RG():
    print("== [RG] integer configurations lie in the regions of the certificates", flush=True)
    bad = tot = 0
    onb = {'E2 n_I = n_hi (d_P = y_Q)': 0, 'E3 z + Delta = 2j-3 (d_Q = y-1)': 0, 'E3 Delta = 2j-3': 0,
           'E1 y = y_max (d = 0)': 0}
    for j in range(4, 41, 2):
        for m in range(3 * j + 1, 6 * j + 2, 2):
            if m < m_type(j):
                continue
            for tag, (yP, yQ, dP, dQ, w, wP) in odd_configs(j, m):
                tot += 1
                if tag[0] == 'E1':
                    y = yP
                    c = 4 * j * j + 6 * j
                    bq = 2 * m + 4 * j + 3
                    ylo2 = c / (bq - Fr(c, bq))
                    ymax = Fr(j * (2 * j + 1), m + 1)
                    bad += not (ylo2 < y <= ymax)
                    onb['E1 y = y_max (d = 0)'] += (y == ymax)
                elif tag[0] == 'E2':
                    nI = tag[3]
                    dl = Fr(yP - yQ)
                    dc = Fr(2 * j * (j - 1), 4 * m + 2 - 3 * j)
                    nhi = (2 * j + 1 + dl - (4 * m + 3) * dl / (2 * j)) / (1 - dl / (2 * j))
                    nlo = (3 + (4 * m + 3) * dl / (2 * j)) / (1 + dl / (2 * j))
                    bad += not (0 <= dl <= dc and nlo <= nI <= nhi)
                    onb['E2 n_I = n_hi (d_P = y_Q)'] += (nI == nhi)
                else:
                    z = 4 * j - tag[1]
                    De = dQ - dP
                    bad += not (De == wP - (w - wP) and z >= 0 and De >= 0 and z + De <= 2 * j - 3
                                and Fr(z * De, w) == yP - yQ)
                    onb['E3 z + Delta = 2j-3 (d_Q = y-1)'] += (z + De == 2 * j - 3)
                    onb['E3 Delta = 2j-3'] += (De == 2 * j - 3)
    print(f"   odd m, even j <= 40, m <= 6j+1: {tot} configurations, out of range: {bad}", flush=True)
    for k_, v_ in onb.items():
        print(f"   on the boundary {k_}: {v_}", flush=True)
    cnt = badE = 0
    for j in range(4, 201, 2):
        c = 4 * j * j + 6 * j
        for y in range(1, 2 * j - 1):
            twom = Fr(c, y) + y - 4 * j - 3
            if twom.denominator != 1 or twom % 2:
                continue
            m = int(twom) // 2
            if m % 2 or m < max(3 * j, m_type(j)):
                continue
            cnt += 1
            badE += not (0 < y <= Fr(8 * j * j + 12 * j, 19 * j + 6) and 2 * y < j)
    print(f"   even m, E1 solutions for j <= 200: {cnt}, outside 0 < y <= Y1 or y >= j/2: {badE}", flush=True)
    RESULTS.append(("RG", bad == 0 and badE == 0))


def sec_PC():
    print("== [PC] positive controls (all rows Y, m = 3)", flush=True)
    random.seed(11)
    exs = []
    v = 31
    D = {1, 3, 5, 8, 9, 11, 13, 14, 15, 24, 25, 27}
    exs.append((8, 3, list(range(v)), lambda a, b: ((b - a) % v) in D))
    D3 = {(0, 1, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 2, 1), (2, 1, 0), (2, 1, 1), (2, 2, 1)}
    V3 = list(product(range(3), repeat=3))
    exs.append((6, 3, V3, lambda a, b: tuple((q - p) % 3 for p, q in zip(a, b)) in D3))
    allok = True
    for j, m, Vs, arc in exs:
        n = len(Vs)
        N = (m + 2) ** 2 + 2 * j - 1
        lam = 2 * m + 2 + 2 * j
        M = m + 1 + j
        A = [[(m + 1 if a == b else 0) + (2 if arc(Vs[a], Vs[b]) else 0) for b in range(n)] for a in range(n)]
        eq = all(sum(A[a][c] * A[b][c] for c in range(n)) == (N if a == b else 0) + lam and
                 sum(A[c][a] * A[c][b] for c in range(n)) == (N if a == b else 0) + lam
                 for a in range(n) for b in range(n))
        B = [[A[a][b] - (m + 1 if a == b else 0) for b in range(n)] for a in range(n)]
        arrow = lambda a, b: B[a][b] == 2
        kinds = {}
        for a in range(n):
            for b in range(a + 1, n):
                kinds.setdefault(arrow(a, b) + arrow(b, a), set()).add(sum(B[a][c] * B[b][c] for c in range(n)))
        mism = 0
        for _ in range(300):
            S = random.sample(range(n), random.randint(1, n))
            vec = [sum(B[r][c] for r in S) for c in range(n)]
            oa = sum(1 for r in S for q in S if r != q and (arrow(r, q) or arrow(q, r)))
            on = len(S) * (len(S) - 1) - oa
            mism += sum(t * t for t in vec) != 4 * M * len(S) + 2 * j * oa + 2 * M * on
        ipok = kinds.get(1) == {2 * j} and kinds.get(0) == {2 * M} and 2 not in kinds
        print(f"   (n,m,p)=({N},{m},{N - m}), j={j}, v={n}: A A^T = A^T A = nI + lam J: {eq}; inner products "
              f"{ {k: sorted(s) for k, s in sorted(kinds.items())} } (one arrow: 2j = {2 * j}, none: 2M = {2 * M}): "
              f"{ipok}; Gram formula mismatches: {mism}; m >= 3j: {m >= 3 * j}", flush=True)
        allok &= eq and ipok and mism == 0
    RESULTS.append(("PC", allok))


if __name__ == "__main__":
    set_idle()
    SECS = {"PC": sec_PC, "RG": sec_RG, "EV": sec_EV, "OD": sec_OD}
    which = sys.argv[1:] or list(SECS)
    for name in which:
        SECS[name]()
    print(f"all as expected: {all(ok for _, ok in RESULTS)}", flush=True)
