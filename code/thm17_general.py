"""thm17_general.py -- Theorem 1.7(c): the steps of Section 6.6 and Lemma 6.12(e) that are inequalities in j and m.

A "certificate" for an expression E in non-negative real variables is: E = N/D with N and D polynomials all of
whose coefficients have one sign and whose constant terms are non-zero; then E > 0 on the whole closed
non-negative orthant.  Each line "name: OK" below is such a certificate (sympy, exact rational coefficients);
"FAIL" lines are printed only where a failure is expected (controls) and are marked so.

Sections (paper, Section 6.6 and Lemma 6.12(e)):
 [T]  Lemma 6.29 (row types): (m^2-1) - g(lam/3) > 0 for j = 2+J, m = 2j+4+t; and
      (m^2+8m-3)^2 - (3m-2)(4m-1)^2 > 0 for m = 34+t (the case a1^2 <= lam with j = (m-4)/2, the worst j).
 [Y0] Lemma 6.30 (no Y index): inequality (3) of Lemma 6.17 for j = 2+J, m = 3j+t, in the case c* >= kappa and, with
      c* = 1+u, kappa = 2+u+v, in the case c* < kappa.  Control: exact test for 2 <= j <= 40, 3j <= m <= 5j-1
      (holds) and m = 3j-1 (fails for every j).
 [OD] Proposition 6.35, j odd: y = j(2j+1)/(m+1), y_Q = 0, w = x (Lemma 6.32).  sigma = -1 at s = 3/2 without the
      penalty (j = 3+J, m = 3j+t; the inequality tends to equality as j -> oo: the limit of the test value is 0);
      sigma = +1 at s = 2 with the penalty (certificate from j = 17 on; it fails for j >= 3, ..., 15 by one or more
      coefficients, printed as a control); the bracket of the penalty; the reduction condition
      s^2 k - theta(2+2k+s^2) > 0 (Lemma 6.34).  Then an exact test (Fractions, s in {i/60}, every c*, both
      sides, penalty) for every odd 3 <= j <= 41 and every m >= 3j with (m+1) | j(2j+1).
 [EV] Proposition 6.35, j even, m = 4j+t: Y4' (delta = 0, w = 4m+2-2j, s = 4/3; covers y = 4j and sigma = -1 in
      E2, E3); E1 (y = 1+u, j = 2y+2v) for both sides at s = 4/3; E3, sigma = +1 (delta = z(2j-1)/x,
      z = (2j-3)r/(1+r), j = 4+J, and the end z = 2j-3); E2, sigma = +1 (delta = dmax r/(1+r) and delta = dmax,
      penalty with y_P/(y_P+1) >= j/(j+1), j = 5+J); the brackets; k_P >= 17/7 in E2, E3.  Control: exact
      enumeration of every configuration allowed by Lemma 6.33 for even 4 <= j <= 20 and m = 4j-1, 4j, 4j+1,
      without the reductions (all excluded, also at m = 4j-1).
 [AY] Lemma 6.12(e) (all rows Y, h >= 8, z0 = 44): gamma = cos(2pi/7) bracketed; f3(45, e), f4(45, e) at
      e = 2 gamma_hi - 1; the constants 8.1 gamma - 5.05 > 0, gamma^2 - 3 gamma + 3/2 > 0, h(8 gamma - 5) +
      gamma^2 + 2 gamma - 1 > 0 for h <= 52; and an exact check that m >= max(4j+1, 81j/20 - 4) satisfies
      (i)-(iv) of Lemma 6.11 with z0 = 44 for every 8 <= h <= 20000.
Expected: every certificate OK (the sigma = +1 lines for j0 <= 15 are the expected FAIL controls); the exact
tests report no failure; "all as expected: True" at the end.
Usage: python thm17_general.py      (sympy; under a minute)
"""
import sys
from fractions import Fraction as Fr
from math import isqrt
import sympy as sp


def set_idle():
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


RESULTS = []


def cert(name, expr, vars_, expect=True):
    expr = sp.together(sp.sympify(expr))
    N, D = sp.fraction(expr)
    N = sp.Poly(sp.expand(N), *vars_)
    D = sp.Poly(sp.expand(D), *vars_)
    sgn = 1 if D.coeffs()[0] > 0 else -1
    zero = tuple([0] * len(vars_))
    nneg = [(mo, c) for mo, c in zip(N.monoms(), N.coeffs()) if c * sgn < 0]
    dneg = [c for c in D.coeffs() if c * sgn < 0]
    c0n = dict(zip(N.monoms(), N.coeffs())).get(zero, 0) * sgn
    c0d = dict(zip(D.monoms(), D.coeffs())).get(zero, 0) * sgn
    ok = not nneg and not dneg and c0n > 0 and c0d > 0
    tag = "OK" if ok else "FAIL"
    if not expect:
        tag += " (expected: control)"
    line = (f"   {name}: {tag}   numerator {len(N.coeffs())} terms, constant {c0n}; "
            f"denominator {len(D.coeffs())} terms, constant {c0d}")
    if nneg:
        line += f"; negative coefficients {len(nneg)}, e.g. {nneg[:2]}"
    print(line, flush=True)
    RESULTS.append((name, ok == expect))
    return ok


J, t, u, v, r = sp.symbols("J t u v r", nonnegative=True)


def section_types():
    print("[T] Lemma 6.29: row types for m >= max(2j+4, 34)")
    j = 2 + J
    m = 2 * j + 4 + t
    lam = 2 * m + 2 + 2 * j
    K = 3 * m + 3 + 2 * j
    cert("(m^2-1) - g(lam/3), j = 2+J, m = 2j+4+t", (m ** 2 - 1) - (lam ** 2 / 9 + K - lam), (J, t))
    m = 34 + t
    cert("(m^2+8m-3)^2 - (3m-2)(4m-1)^2, m = 34+t", (m ** 2 + 8 * m - 3) ** 2 - (3 * m - 2) * (4 * m - 1) ** 2, (t,))
    x = sp.symbols("x")
    roots = sp.Poly((x ** 2 + 8 * x - 3) ** 2 - (3 * x - 2) * (4 * x - 1) ** 2, x).real_roots()
    print("   real roots of the second polynomial:", [round(float(z), 4) for z in roots])


def star0_exact(j, m):
    kap = 2 * j - 1
    th = Fr(kap, m + 2)
    x = 4 * m + 3 + 2 * j
    eta = (kap - th) / x
    phi = lambda c: Fr(c) / (c + th)
    cases = [(1 + th / kap, 2 * phi(kap))] + [(1 + th / c, (c + kap) * phi(c) / c) for c in range(1, kap)]
    return all((a0 + eta) * (1 / W + eta) < (1 - eta) ** 2 for a0, W in cases)


def section_y0():
    print("[Y0] Lemma 6.30: no Y index, m >= 3j")
    j = 2 + J
    m = 3 * j + t
    k = 2 * j - 1
    th = k / (m + 2)
    x = 4 * m + 3 + 2 * j
    eta = (k - th) / x
    a0 = 1 + th / k
    Winv = (k + th) / (2 * k)
    cert("(3), c* >= kappa: (1-eta)^2 - (a0+eta)(1/W+eta)", (1 - eta) ** 2 - (a0 + eta) * (Winv + eta), (J, t))
    c = 1 + u
    k = 2 + u + v
    j = (k + 1) / 2
    m = 3 * j + t
    th = k / (m + 2)
    x = 4 * m + 3 + 2 * j
    eta = (k - th) / x
    a0 = 1 + th / c
    Winv = (c + th) / (c + k)
    cert("(3), c* = 1+u < kappa = 2+u+v", (1 - eta) ** 2 - (a0 + eta) * (Winv + eta), (u, v, t))
    holds = all(star0_exact(jj, mm) for jj in range(2, 41) for mm in range(3 * jj, 5 * jj))
    fails = [jj for jj in range(2, 41) if not star0_exact(jj, 3 * jj - 1)]
    print(f"   exact: holds for all 2 <= j <= 40, 3j <= m <= 5j-1: {holds}; fails at m = 3j-1 for j = 2..40: {fails == list(range(2, 41))}")
    RESULTS.append(("[Y0] exact", holds and fails == list(range(2, 41))))


def test_value(j, m, k, s, F, w):
    th = (2 * j - 1) / (m + 2)
    return 1 + th / k + s ** 2 * (k + th) / (2 * k) - 2 * s + F / w


def reduction(j, m, k, s):
    th = (2 * j - 1) / (m + 2)
    return s ** 2 * k - th * (2 + 2 * k + s ** 2)


def odd_setup(j, m):
    kap = 2 * j - 1
    th = kap / (m + 2)
    M = m + 1 + j
    y = j * (2 * j + 1) / (m + 1)
    x = 4 * m + 3 + 2 * j - y
    return kap, th, M, y, x


def odd_V(j, m, sig, s):
    kap, th, M, y, x = odd_setup(j, m)
    F = (kap - th + y ** 2 / (4 * j - y)) * (1 + s) ** 2 - 2 * sig * y * (1 + s) * (1 - s)
    return test_value(j, m, kap - sig * y, s, F, x)


def odd_pen(j, m, s):
    kap, th, M, y, x = odd_setup(j, m)
    tt = (1 + s) * 2 * j / (4 * j - y)                # > 1, so |beta| = t - 1 for sigma = +1
    br = (M - j) * (tt - 1) - (1 + tt)
    return 2 * y * br ** 2 / ((m + 2) * M * (y + 1)), br


def odd_exact(j, m):
    S = [Fr(i, 60) for i in range(1, 241)]
    kap = 2 * j - 1
    th = Fr(kap, m + 2)
    M = m + 1 + j
    y = Fr(j * (2 * j + 1), m + 1)
    assert y.denominator == 1
    y = int(y)
    x = 4 * m + 3 + 2 * j - y
    assert Fr(M * (4 * j - y), j) == x
    phi = lambda c: Fr(c) / (c + th)
    for sig in (1, -1):
        k = kap - sig * y
        assert k > 0
        lst = [(1 + th / k, 2 * phi(k))] + [(1 + th / c, (c + k) * phi(c) / c) for c in range(1, k)]
        for a0, W in lst:
            found = False
            for s in S:
                Fs = (kap - th + Fr(y * y, 4 * j - y)) * (1 + s) ** 2 - 2 * sig * y * (1 + s) * (1 - s)
                q = a0 + s * s / W - 2 * s + Fs / x
                tt = (1 + s) * Fr(2 * j, 4 * j - y)
                beta, alpha = ((1 - tt), (1 + tt)) if sig == 1 else ((s - tt), (s + tt))
                br = (M - j) * abs(beta) - alpha
                pe = 2 * y * br * br / ((m + 2) * M * (y + 1)) if br > 0 else 0
                if q < pe:
                    found = True
                    break
            if not found:
                return False
    return True


def section_odd():
    print("[OD] Proposition 6.35, j odd (Lemma 6.32: y(m+1) = j(2j+1), y_Q = 0, w = x)")
    jj = 3 + J
    mm = 3 * jj + t
    kap, th, M, y, x = odd_setup(jj, mm)
    print("   x - M(4j-y)/j =", sp.simplify(x - M * (4 * jj - y) / jj))
    s = sp.Rational(3, 2)
    cert("sigma=-1, s=3/2, no penalty, j = 3+J, m = 3j+t: -V", -odd_V(jj, mm, -1, s), (J, t))
    cert("   reduction sigma=-1, s=3/2", reduction(jj, mm, kap + y, s), (J, t))
    jinf = sp.symbols("jinf", positive=True)
    lim = sp.limit(odd_V(jinf, 3 * jinf, -1, sp.Rational(3, 2)), jinf, sp.oo)
    lim2 = sp.limit(jinf * odd_V(jinf, 3 * jinf, -1, sp.Rational(3, 2)), jinf, sp.oo)
    print(f"   limit of V(sigma=-1, s=3/2) at m = 3j as j -> oo: {lim}; limit of j*V: {lim2} (the margin is of order 1/j)")
    RESULTS.append(("[OD] limit", bool(lim == 0) and bool(lim2 < 0)))
    s = sp.Integer(2)
    for J0 in (3, 5, 7, 9, 11, 13, 15, 17):
        jj = J0 + J
        mm = 3 * jj + t
        p, br = odd_pen(jj, mm, s)
        cert(f"sigma=+1, s=2, penalty, j = {J0}+J: pen - V", p - odd_V(jj, mm, 1, s), (J, t), expect=(J0 >= 17))
    jj = 17 + J
    mm = 3 * jj + t
    p, br = odd_pen(jj, mm, s)
    cert("   bracket of the penalty, j = 17+J", br, (J, t))
    jj = 3 + J
    mm = 3 * jj + t
    kap, th, M, y, x = odd_setup(jj, mm)
    cert("   reduction sigma=+1, s=2, j = 3+J", reduction(jj, mm, kap - y, s), (J, t))
    bad = []
    for j in range(3, 42, 2):
        N = j * (2 * j + 1)
        ms = [d - 1 for d in range(1, N + 1) if N % d == 0 and d - 1 >= 3 * j]
        res = [(m, odd_exact(j, m)) for m in ms]
        bad += [(j, m) for m, ok in res if not ok]
        print(f"   exact, j={j}: m with (m+1) | j(2j+1), m >= 3j: {ms} -> all excluded: {all(ok for _, ok in res)}", flush=True)
    RESULTS.append(("[OD] exact", not bad))


def even_E2(j, m, d, s):
    kap = 2 * j - 1
    th = kap / (m + 2)
    M = m + 1 + j
    wmin = 4 * m + 2 - 2 * j
    F = (kap - th + d ** 2 / (2 * j)) * (1 + s) ** 2 + 2 * d * (s ** 2 - 1)
    tt = (1 + s) * (j + d / 2) / (2 * j)
    br = (M - j) * (tt - 1) - (1 + tt)
    pen = 2 * (sp.Integer(1) * j / (j + 1)) * br ** 2 / ((m + 2) * M)
    return pen - test_value(j, m, kap - d, s, F, wmin), br


def even_passes(j, m, y, yP, yQ, w):
    SG = [Fr(4, 3), Fr(3, 2), Fr(5, 4), Fr(1)] + [Fr(i, 24) for i in range(1, 73)]
    kap = 2 * j - 1
    th = Fr(kap, m + 2)
    M = m + 1 + j
    d = yP - yQ
    phi = lambda c: Fr(c) / (c + th)
    for sig in (1, -1):
        k = kap - sig * d
        if k <= 0:
            return False
        lst = [(1 + th / k, 2 * phi(k))] + [(1 + th / c, (c + k) * phi(c) / c) for c in range(1, k)]
        for a0, W in lst:
            ok = False
            for s in SG:
                Fs = (kap - th + (Fr(d * d, 4 * j - y) if y < 4 * j else 0)) * (1 + s) ** 2 - 2 * sig * d * (1 + s) * (1 - s)
                q = a0 + s * s / W - 2 * s + Fs / w
                if y < 4 * j:
                    tt = (1 + s) * Fr(2 * j - yQ, 4 * j - y)
                    beta, al = ((1 - tt), (1 + tt)) if sig == 1 else ((s - tt), (s + tt))
                    br = (M - j) * abs(beta) - al
                    pe = 2 * yP * br * br / ((m + 2) * M * (yP + 1)) if br > 0 else 0
                else:
                    pe = 0
                if q < pe:
                    ok = True
                    break
            if not ok:
                return False
    return True


def even_configs(j, m):
    x0 = 4 * m + 3 + 2 * j
    for y in range(1, 2 * j):                                     # E1
        if y * (m + 1) <= j * (2 * j + 1):
            yield ("E1", y, y, 0, x0 - y)
    y = 2 * j                                                     # E2
    for nI in range(0, 2 * j + 2):
        w = x0 - y - nI
        for yQ in range(1, j + 1):
            yP = y - yQ
            d = yP - yQ
            if d * w <= 2 * j * (yP - 1):
                yield ("E2", y, yP, yQ, w)
    for y in range(2 * j + 3, 4 * j + 1):                         # E3 and y = 4j
        w = x0 - y
        for yQ in range(1, y // 2 + 1):
            yP = y - yQ
            if yP > 2 * j:
                continue
            d = yP - yQ
            if y < 4 * j and d * w > (4 * j - y) * (yP - 1):
                continue
            yield ("E3", y, yP, yQ, w)


def section_even():
    print("[EV] Proposition 6.35, j even, m >= 4j (Lemma 6.33: cases E1, E2, E3)")
    s = sp.Rational(4, 3)
    j = 2 + J
    m = 4 * j + t
    kap = 2 * j - 1
    th = kap / (m + 2)
    cert("Y4': delta=0, w=4m+2-2j, s=4/3, j = 2+J, m = 4j+t: -V", -test_value(j, m, kap, s, (kap - th) * (1 + s) ** 2, 4 * m + 2 - 2 * j), (J, t))
    cert("   theta < 1/2: 1/2 - theta", sp.Rational(1, 2) - th, (J, t))
    cert("   reduction Y4' (k = kappa; sigma=-1 has k >= kappa), s=4/3", reduction(j, m, kap, s), (J, t))
    cert("   sigma=-1 in E3 reduces to Y4': 2x - 7(2j-1) with x >= 4m+3-2j", 2 * (4 * m + 3 - 2 * j) - 7 * (2 * j - 1), (J, t))
    cert("   sigma=-1 in E2 reduces to Y4': 2w - 7(2j-1) with w >= 4m+2-2j", 2 * (4 * m + 2 - 2 * j) - 7 * (2 * j - 1), (J, t))
    y = 1 + u
    j = 2 * y + 2 * v
    m = 4 * j + t
    kap = 2 * j - 1
    th = kap / (m + 2)
    x = 4 * m + 3 + 2 * j - y
    for sig in (1, -1):
        F = (kap - th + y ** 2 / (4 * j - y)) * (1 + s) ** 2 - 2 * sig * y * (1 + s) * (1 - s)
        cert(f"E1 (y = 1+u, j = 2y+2v, w = x), sigma={sig:+d}, s=4/3: -V", -test_value(j, m, kap - sig * y, s, F, x), (u, v, t))
        cert(f"   reduction E1, sigma={sig:+d}, s=4/3", reduction(j, m, kap - sig * y, s), (u, v, t))
    j = 4 + J
    m = 4 * j + t
    kap = 2 * j - 1
    th = kap / (m + 2)
    z = (2 * j - 3) * r / (1 + r)
    x = 4 * m + 3 - 2 * j + z
    d = z * (2 * j - 1) / x
    F = (kap - th + d ** 2 / z) * (1 + s) ** 2 + 2 * d * (s ** 2 - 1)
    cert("E3, sigma=+1, delta = z(2j-1)/x, z = (2j-3)r/(1+r), j = 4+J: -V", -test_value(j, m, kap - d, s, F, x), (J, t, r))
    z = 2 * j - 3
    x = 4 * m + 3 - 2 * j + z
    d = z * (2 * j - 1) / x
    F = (kap - th + d ** 2 / z) * (1 + s) ** 2 + 2 * d * (s ** 2 - 1)
    cert("E3, sigma=+1, end z = 2j-3: -V", -test_value(j, m, kap - d, s, F, x), (J, t))
    D3 = (2 * j - 3) * (2 * j - 1) / (4 * m + 3 - 2 * j)
    cert("   E3: k_P - 17/7 >= kappa - (2j-3)(2j-1)/(4m+3-2j) - 17/7", kap - D3 - sp.Rational(17, 7), (J, t))
    cert("   reduction E3, sigma=+1, s=4/3, k = kappa - (2j-3)(2j-1)/(4m+3-2j)", reduction(j, m, kap - D3, s), (J, t))
    j = 5 + J
    m = 4 * j + t
    kap = 2 * j - 1
    wmin = 4 * m + 2 - 2 * j
    dmax = 2 * j * (2 * j - 1) / wmin
    e, b = even_E2(j, m, dmax * r / (1 + r), s)
    cert("E2, sigma=+1, delta = dmax r/(1+r), j = 5+J: pen - V", e, (J, t, r))
    cert("   bracket of the penalty", b, (J, t, r))
    e, b = even_E2(j, m, dmax, s)
    cert("E2, sigma=+1, delta = dmax: pen - V", e, (J, t))
    cert("   E2: k_P - 17/7 >= kappa - dmax - 17/7", kap - dmax - sp.Rational(17, 7), (J, t))
    cert("   reduction E2, sigma=+1, s=4/3, k = kappa - dmax", reduction(j, m, kap - dmax, s), (J, t))
    fails = []
    for jj in range(4, 21, 2):
        for mm in (4 * jj - 1, 4 * jj, 4 * jj + 1):
            cnt = {}
            bad = []
            for lab, yy, yP, yQ, w in even_configs(jj, mm):
                cnt[lab] = cnt.get(lab, 0) + 1
                if not even_passes(jj, mm, yy, yP, yQ, w):
                    bad.append((lab, yy, yP, yQ, w))
            print(f"   exact, j={jj}, m={mm}: configurations {cnt}, not excluded {bad}", flush=True)
            fails += bad
    RESULTS.append(("[EV] exact", not fails))


def section_allY():
    print("[AY] Lemma 6.12(e): all rows Y, h >= 8, z0 = 44")
    cub = lambda x: 8 * x ** 3 + 4 * x ** 2 - 4 * x - 1
    lo, hi = Fr(62348980, 10 ** 8), Fr(62348981, 10 ** 8)
    ok = cub(lo) < 0 < cub(hi)
    print(f"   8g^3+4g^2-4g-1 changes sign on [0.62348980, 0.62348981]: {ok}")
    e = 2 * hi - 1
    f3 = (45 + 1 + e) * (1 - 3 * e - e * e) - 9
    f4 = 45 * (1 - 2 * e - e * e) - (8 + 7 * e + 4 * e * e + e ** 3)
    print(f"   e = 2*0.62348981-1 = {float(e)}: f3(45,e) = {float(f3):.6f}, f4(45,e) = {float(f4):.6f}")
    E = sp.symbols("E")
    d3 = sp.diff((45 + 1 + E) * (1 - 3 * E - E ** 2) - 9, E)
    d4 = sp.diff(45 * (1 - 2 * E - E ** 2) - (8 + 7 * E + 4 * E ** 2 + E ** 3), E)
    print(f"   d f3/de = {sp.expand(d3)}, d f4/de = {sp.expand(d4)} (negative for e >= 0)")
    c1 = Fr(81, 10) * lo - Fr(505, 100)
    c2 = hi * hi - 3 * hi + Fr(3, 2)
    c3 = 52 * (8 * hi - 5) + lo * lo + 2 * lo - 1
    print(f"   8.1g-5.05 > {float(c1):.6g}; g^2-3g+3/2 > {float(c2):.6g}; 52(8g-5)+g^2+2g-1 > {float(c3):.6g}")
    ok = ok and f3 > 0 and f4 > 0 and c1 > 0 and c2 > 0 and c3 > 0
    SC = 10 ** 12

    def cond(h, mu):
        q = (mu - h) ** 2 + mu
        eh = Fr(2 * (isqrt(q * SC * SC) + 1), SC) - 2 * (mu - h) - 1
        Rr = 4 * mu - 2 - 4 * h
        return (mu > 5 * h and lo * lo + 2 * (mu - h) * lo - mu > 0 and eh <= Fr(3, 10)
                and (45 + 1 + eh) * (1 - 3 * eh - eh * eh) - 9 > 0
                and 45 * (1 - 2 * eh - eh * eh) - (8 + 7 * eh + 4 * eh * eh + eh ** 3) > 0
                and Rr - 44 > 2 * mu and Rr >= 87
                and 4 * mu * mu - (26 + 20 * h) * mu + 16 * h * h + 36 * h + 18 > 0 and mu > 3 * h + 3)
    bad = []
    for h in range(8, 20001):
        j = 2 * h
        mm = max(4 * j + 1, -((-(81 * j - 80)) // 20))
        if mm % 2 == 0:
            mm += 1
        if not cond(h, (mm + 1 + j) // 2):
            bad.append(h)
    print(f"   m >= max(4j+1, 81j/20-4) satisfies (i)-(iv) with z0 = 44 for every 8 <= h <= 20000: {not bad}")
    first = next(h for h in range(8, 200) if not cond(h, 5 * h + 1))
    print(f"   least h for which mu = 5h+1 violates (i): {first} (so 4j+1 alone suffices exactly for h <= 52)")
    g = (lo + hi) / 2
    print(f"   asymptotic wall: m ~ {float(2 * g / (2 * g - 1) - 1):.5f} j {float(-2 * g * g / (2 * g - 1) - 1):+.4f}")
    RESULTS.append(("[AY]", ok and not bad and first == 53))


if __name__ == "__main__":
    set_idle()
    section_types()
    section_y0()
    section_odd()
    section_even()
    section_allY()
    print("summary:", sum(ok for _, ok in RESULTS), "of", len(RESULTS), "as expected")
    print("all as expected:", all(ok for _, ok in RESULTS))
