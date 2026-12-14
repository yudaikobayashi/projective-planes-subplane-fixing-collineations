"""thm17_evenj_cert.py -- Theorem 1.7(c) for k = 3 mod 4 (version 8): the certificates of Section 6.7 (even j).

Setting (paper, Sections 6.6 and 6.7): j even, m >= 3j, all rows and columns of type X or Y, x >= 1, y >= 1;
one component Gamma with sides P, Q (y_P >= y_Q Y indices linked to P, Q), n_I X indices outside Gamma,
d_P = 2M - w_P - n_I, d_Q = 2M - w_Q - n_I arrows from a Y index of Y_P, Y_Q to other Y indices.
The test of Lemma 6.34 is used with the sharper penalty of Lemma 6.37 (U = V_P + b V_Q, exact Gram matrix):
  V = 1 + theta/k + s^2 (k+theta)/(2k) - 2s + F/w,  k = kappa - sigma delta,
  F = (kappa - theta + delta (w_P - w_Q)/w)(1+s)^2 - 2 sigma delta (1+s)(1-s),
  t = (1+s) w_P / w;  sigma = +1: b_P = 1-t, S_P = 1+t, S_Q = s + (1+s-t);  sigma = -1: b_P = s-t, S_P = s+t,
  S_Q = 1 + (1+s-t);  LB = |b_P| (M-j) |y_P - b y_Q| - y_P S_P - |b| y_Q S_Q;
  ||U||^2 = G_P + b^2 G_Q + 4 b j y_P y_Q,  G_P = 2M y_P (y_P+1) - 2(M-j) y_P (d_P - y_Q)  (likewise G_Q);
  pen = 4 LB^2 / ((m+2) ||U||^2).
For each sigma the script certifies k > 0, condition (i) s^2 k >= theta(2 + 2k + s^2), the sign of b_P, LB > 0,
||U||^2 > 0 and pen - V > 0 (Lemma 6.34(ii)).

A certificate for an expression E in non-negative real variables: E = N/D with N, D polynomials whose
coefficients all have one sign and whose constant terms are non-zero (with that sign); then E > 0 on the closed
non-negative orthant.  Each substitution below maps the closed non-negative orthant onto (a superset of) the
closed region of the parameters; where a substitution x = L + (U-L)/(1+r) leaves the end x = L open, that end
is certified separately ("edge", "corner").

Sections:
 [H]  The identities used in the proofs (sympy): the even-m E1 equation y^2 - (2m+4j+3)y + 4j^2+6j = 0;
      for E2, d_P + d_Q = 4j+1-n_I, d_Q - d_P = w delta/(2j), the identity
      (d_P - y_Q) + (2j-1-d_Q) = (2j(j-1) - delta(w-j))/(2j) and the bounds n_lo(delta) <= n_I <= n_hi(delta);
      for E3, w_P - w_Q = delta x/z and d_Q <= y-1 <=> z + Delta <= 2j-3; the closed form of the E2 penalty
      for even m.
 [A1] Even m, E1 (Proposition 6.38): y_Q = 0, n_I = 0, d_P = y-1.  Parametrised by y: y = Y1/(1+u),
      Y1 = (4j^2+6j)/(19j/2+3), m = ((4j^2+6j)/y + y - 4j - 3)/2, j = 20+J, s = 3.
      Control: the same certificate with j = 12+J fails (printed, expected).
 [A2] Even m, E2: y_P = y_Q = j, n_I = 3, w = 4m; j = 4+J, m = 3j+t, s = 2, b = -1.
 [B1] Odd m, E1 (Proposition 6.39): y in (y_lo2, y_max], y_max = j(2j+1)/(m+1), y_lo2 = c/(b - c/b),
      c = 4j^2+6j, b = 2m+4j+3; y = y_lo2 + (y_max - y_lo2)/(1+r), j = 16+J, m = 3j+t;
      sigma = -1 at s = 3/2 without penalty, sigma = +1 at s = 2 with the penalty (b = 0).
 [B2] Odd m, E2: delta in [0, dc], dc = 2j(j-1)/(4m+2-3j), n_I in [n_lo(delta), n_hi(delta)]; j = 12+J,
      m = 3j+t, s = 4, b = -1.  main: delta = dc/(1+r1), n_I = n_hi - (n_hi-n_lo) r2/(1+r2);
      edge A: delta = 0, n_I = 2j+1 - (2j-2) r/(1+r);  edge B: n_I = n_lo(delta), delta = dc/(1+r);
      corner: delta = 0, n_I = 3.
 [B3] Odd m, E3 (y = 4j included): z = 4j - y, Delta = d_Q - d_P = w_P - w_Q >= 0, z + Delta <= 2j-3;
      j = 6+J, m = 3j+t, s = 6, b = -1.  main: Delta = (2j-3)/(1+r2), z = (2j-3-Delta)/(1+r1);
      edge Delta = 0; edge z = 0; corner z = Delta = 0.
Expected: every line OK except the [A1] control (j = 12+J), which is printed as an expected failure;
last line "all as expected: True".
Usage: python thm17_evenj_cert.py [section ...]    (sections H A1 A2 B1 B2 B3; default all; sympy;
       about two minutes in all)
"""
import sys
import sympy as sp
from sympy import QQ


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


# ---------------------------------------------------------------- rational functions on sympy Polys
class RF:
    gens = None
    cancel = 0          # 0: never; d > 0: divide out the gcd when a degree exceeds d

    def __init__(self, n, d=None):
        if not isinstance(n, sp.Poly):
            n = sp.Poly(n, *RF.gens, domain=QQ)
        if d is None:
            d = sp.Poly(1, *RF.gens, domain=QQ)
        elif not isinstance(d, sp.Poly):
            d = sp.Poly(d, *RF.gens, domain=QQ)
        if RF.cancel and (n.total_degree() > RF.cancel or d.total_degree() > RF.cancel):
            g = n.gcd(d)
            if g.total_degree() > 0:
                n, d = n.exquo(g), d.exquo(g)
        self.n, self.d = n, d

    @staticmethod
    def c(x):
        if isinstance(x, RF):
            return x
        return RF(sp.Poly(sp.Rational(x) if not isinstance(x, sp.Basic) else x, *RF.gens, domain=QQ))

    def __add__(self, o):
        o = RF.c(o)
        if self.d == o.d:
            return RF(self.n + o.n, self.d)
        return RF(self.n * o.d + o.n * self.d, self.d * o.d)
    __radd__ = __add__

    def __neg__(self):
        return RF(-self.n, self.d)

    def __sub__(self, o):
        return self + (-RF.c(o))

    def __rsub__(self, o):
        return RF.c(o) + (-self)

    def __mul__(self, o):
        o = RF.c(o)
        return RF(self.n * o.n, self.d * o.d)
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = RF.c(o)
        return RF(self.n * o.d, self.d * o.n)

    def __rtruediv__(self, o):
        return RF.c(o) / self

    def __pow__(self, e):
        return RF(self.n ** e, self.d ** e)

    def value(self, vals):
        pt = dict(zip(RF.gens, vals))
        return self.n.eval(pt) / self.d.eval(pt)


def init(*names):
    syms = sp.symbols(names, nonnegative=True)
    RF.gens = syms
    return [RF(sp.Poly(s, *syms, domain=QQ)) for s in syms]


RESULTS = []


def cert(name, e, expect=True):
    N, D = e.n, e.d
    nc, dc = N.coeffs(), D.coeffs()
    z = tuple([0] * len(RF.gens))
    c0N = N.as_dict().get(z, 0)
    c0D = D.as_dict().get(z, 0)
    ok = any(all(sg * c >= 0 for c in nc) and all(sg * c >= 0 for c in dc) and sg * c0N > 0 and sg * c0D > 0
             for sg in (1, -1))
    nneg = sum(1 for c in nc if c < 0)
    npos = sum(1 for c in nc if c > 0)
    tag = "OK  " if ok else "FAIL"
    if not expect:
        tag += " (expected: control)"
    print(f"  {tag} {name}: numerator {len(nc)} terms, degree {N.total_degree()} (+{npos}/-{nneg}); "
          f"denominator {len(dc)} terms; constants {float(c0N):.4g}, {float(c0D):.4g}", flush=True)
    RESULTS.append((name, ok == expect))
    return ok


# ---------------------------------------------------------------- the test (Lemmas 6.34 and 6.37)
def parts(j, m, yP, yQ, dP, dQ, w, wP, sig, s, b, bsign):
    """k, condition (i), V, b_P, LB, ||U||^2 for U = V_P + b V_Q; bsign = known sign of b_P"""
    kap = 2 * j - 1
    th = kap / (m + 2)
    M = m + 1 + j
    dl = yP - yQ
    wQ = w - wP
    k = kap - sig * dl
    F = (kap - th + dl * (wP - wQ) / w) * (1 + s) ** 2 - 2 * sig * dl * (1 + s) * (1 - s)
    V = 1 + th / k + s * s * (k + th) / (2 * k) - 2 * s + F / w
    ci = s * s * k - th * (2 + 2 * k + s * s)
    t = (1 + s) * wP / w
    if sig == 1:
        bP, SP, SQ = 1 - t, 1 + t, s + (1 + s - t)
    else:
        bP, SP, SQ = s - t, s + t, 1 + (1 + s - t)
    LB = bsign * bP * (M - j) * (yP - b * yQ) - yP * SP - abs(b) * yQ * SQ
    GP = 2 * M * yP * (yP + 1) - 2 * (M - j) * yP * (dP - yQ)
    GQ = 2 * M * yQ * (yQ + 1) - 2 * (M - j) * yQ * (dQ - yP)
    N2 = GP + b * b * GQ + 4 * b * j * yP * yQ
    return dict(k=k, ci=ci, V=V, bP=bP, LB=LB, N2=N2)


def checks(j, m, yP, yQ, dP, dQ, w, wP, s, sigs=(1, -1), pen=True, b=-1, expect=True):
    for sig in sigs:
        bs = -1 if sig == 1 else 1
        p = parts(j, m, yP, yQ, dP, dQ, w, wP, sig, s, b, bs)
        cert(f"sigma={sig:+d} k > 0", p['k'])
        cert(f"sigma={sig:+d} (i)", p['ci'])
        if not pen:
            cert(f"sigma={sig:+d} -V > 0 (no penalty)", -p['V'], expect)
            continue
        cert(f"sigma={sig:+d} sign of b_P is {bs:+d}", bs * p['bP'])
        cert(f"sigma={sig:+d} LB > 0", p['LB'])
        cert(f"sigma={sig:+d} ||U||^2 > 0", p['N2'])
        pn = 4 * p['LB'] * p['LB'] / ((m + 2) * p['N2'])
        cert(f"sigma={sig:+d} pen - V > 0", pn - p['V'], expect)


# ---------------------------------------------------------------- sections
def sec_H():
    print("== [H] identities (sympy)", flush=True)
    j, m, y, nI, dl, wP, wQ, z, De = sp.symbols('j m y n_I delta w_P w_Q z Delta', real=True)
    M = m + 1 + j

    def chk(name, expr):
        ok = sp.simplify(expr) == 0
        print(f"  {name}: {ok}", flush=True)
        RESULTS.append((name, ok))
    # E1: balance w_P (2j - y) = w_Q 2j, w = x
    x = 4 * m + 3 + 2 * j - y
    s1 = sp.solve([wP * (2 * j - y) - wQ * 2 * j, wP + wQ - x], [wP, wQ], dict=True)[0]
    dP = 2 * M - s1[wP]
    chk("E1: d_P = 2(j(2j+1) - y(m+1))/(4j-y)", dP - 2 * (j * (2 * j + 1) - y * (m + 1)) / (4 * j - y))
    q = y ** 2 - (2 * m + 4 * j + 3) * y + 4 * j ** 2 + 6 * j
    chk("E1: (d_P - (y-1))(4j-y) = y^2 - (2m+4j+3)y + 4j^2+6j", sp.together((dP - (y - 1)) * (4 * j - y) - q))
    chk("E1: q(j/2) = j(9j - 4m + 18)/4", q.subs(y, j / 2) - j * (9 * j - 4 * m + 18) / 4)
    # E2: y = 2j, y_P = j + delta/2, y_Q = j - delta/2, w = 4m+3-n_I
    w = 4 * m + 3 - nI
    yP, yQ = j + dl / 2, j - dl / 2
    s2 = sp.solve([wP * (2 * j - yP) - wQ * (2 * j - yQ), wP + wQ - w], [wP, wQ], dict=True)[0]
    dP2 = 2 * M - s2[wP] - nI
    dQ2 = 2 * M - s2[wQ] - nI
    chk("E2: d_P + d_Q = 4j + 1 - n_I", dP2 + dQ2 - (4 * j + 1 - nI))
    chk("E2: d_Q - d_P = w delta/(2j)", dQ2 - dP2 - w * dl / (2 * j))
    chk("E2: (d_P - y_Q) + (2j-1-d_Q) = (2j(j-1) - delta(w-j))/(2j)",
        (dP2 - yQ) + (2 * j - 1 - dQ2) - (2 * j * (j - 1) - dl * (w - j)) / (2 * j))
    nhi = (2 * j + 1 + dl - (4 * m + 3) * dl / (2 * j)) / (1 - dl / (2 * j))
    nlo = (3 + (4 * m + 3) * dl / (2 * j)) / (1 + dl / (2 * j))
    chk("E2: d_P - y_Q = (1 - delta/(2j))(n_hi - n_I)/2", (dP2 - yQ) - (1 - dl / (2 * j)) * (nhi - nI) / 2)
    chk("E2: 2j-1 - d_Q = (1 + delta/(2j))(n_I - n_lo)/2", (2 * j - 1 - dQ2) - (1 + dl / (2 * j)) * (nI - nlo) / 2)
    chk("E2: n_hi(0) = 2j+1, n_lo(0) = 3", (nhi.subs(dl, 0) - (2 * j + 1)) ** 2 + (nlo.subs(dl, 0) - 3) ** 2)
    # E3: n_I = 0, y = 4j - z
    yy = 4 * j - z
    xx = 4 * m + 3 + 2 * j - yy
    yP3, yQ3 = (yy + dl) / 2, (yy - dl) / 2
    s3 = sp.solve([wP * (2 * j - yP3) - wQ * (2 * j - yQ3), wP + wQ - xx], [wP, wQ], dict=True)[0]
    chk("E3: (w_P - w_Q) z = delta x", (s3[wP] - s3[wQ]) * z - dl * xx)
    dP3 = 2 * M - s3[wP]
    dQ3 = 2 * M - s3[wQ]
    chk("E3: d_P + d_Q = 2j + 1 + y", dP3 + dQ3 - (2 * j + 1 + yy))
    chk("E3: (y-1) - d_Q = (2j-3 - z - Delta)/2 with Delta = d_Q - d_P",
        ((yy - 1) - (dP3 + dQ3 + De) / 2) - (2 * j - 3 - z - De) / 2)
    # closed form of the even-m E2 penalty (y_P = y_Q = j, d_P = d_Q = 2j-1, w_P = w_Q, t = (1+s)/2), s = 1+e > 1
    e = sp.Symbol('e', positive=True)
    s = 1 + e
    t = (1 + s) / 2
    G = 2 * M * j * (j + 1) - 2 * (M - j) * j * (2 * j - 1 - j)
    chk("E2 even m: ||V_P - V_Q||^2 = 2G - 4j^3 = 4j(2m+2+j)", 2 * G - 4 * j ** 3 - 4 * j * (2 * m + 2 + j))
    for sig in (1, -1):
        bP, SP, SQ = ((1 - t), 1 + t, s + (1 + s - t)) if sig == 1 else ((s - t), s + t, 1 + (1 + s - t))
        absbP = -bP if sig == 1 else bP
        chk(f"E2 even m, sigma={sig:+d}: |b_P| = (s-1)/2", absbP - e / 2)
        chk(f"E2 even m, sigma={sig:+d}: |b_P|(M-j)2j - j S_P - j S_Q = j[(m+1)(s-1) - 2(1+s)]",
            absbP * (M - j) * 2 * j - j * SP - j * SQ - j * ((m + 1) * e - 2 * (1 + s)))


def sec_A1():
    print("== [A1] even m, E1: tournament d_P = y-1; y = Y1/(1+u), j = J0+J, s = 3", flush=True)
    for J0, expect in ((20, True), (12, False)):
        RF.cancel = 0
        J, u = init('J', 'u')
        j = J + J0
        Y1 = (8 * j * j + 12 * j) / (19 * j + 6)
        y = Y1 / (1 + u)
        m = ((19 * j + 6) * (1 + u) / 2 + y - 4 * j - 3) / 2
        x = 4 * m + 3 + 2 * j - y
        wP = 2 * j * x / (4 * j - y)
        q = y * y - (2 * m + 4 * j + 3) * y + 4 * j * j + 6 * j
        print(f" j = {J0} + J{'' if expect else '  (control: expected to fail)'}", flush=True)
        print(f"  q(y) = 0 identically: {q.n.is_zero}", flush=True)
        RESULTS.append(("A1 q(y) = 0", q.n.is_zero))
        if expect:
            cert("4j - y > 0", 4 * j - y)
            checks(j, m, y, 0, y - 1, 0, x, wP, sp.Integer(3), b=0)
        else:
            for sig in (1, -1):
                bs = -1 if sig == 1 else 1
                p = parts(j, m, y, 0, y - 1, 0, x, wP, sig, sp.Integer(3), 0, bs)
                pn = 4 * p['LB'] * p['LB'] / ((m + 2) * p['N2'])
                if sig == -1:
                    cert(f"sigma={sig:+d} pen - V > 0", pn - p['V'], expect=False)


def sec_A2():
    print("== [A2] even m, E2: y_P = y_Q = j, n_I = 3, w = 4m; j = 4+J, m = 3j+t, s = 2, b = -1", flush=True)
    RF.cancel = 0
    J, t = init('J', 't')
    j = J + 4
    m = 3 * j + t
    checks(j, m, j, j, 2 * j - 1, 2 * j - 1, 4 * m, 2 * m, sp.Integer(2))
    cert("m - 5 > 0", m - 5)


def sec_B1():
    print("== [B1] odd m, E1: y in (y_lo2, y_max]; j = 16+J, m = 3j+t", flush=True)
    RF.cancel = 8
    J, t, r = init('J', 't', 'r')
    j = J + 16
    m = 3 * j + t
    M = m + 1 + j
    c = 4 * j * j + 6 * j
    bq = 2 * m + 4 * j + 3
    ylo1 = c / bq
    ylo2 = c / (bq - ylo1)
    ymax = j * (2 * j + 1) / (m + 1)
    y = ylo2 + (ymax - ylo2) / (1 + r)
    x = 4 * m + 3 + 2 * j - y
    wP = 2 * j * x / (4 * j - y)
    d = 2 * M - wP
    print(" sigma = -1, s = 3/2, without penalty", flush=True)
    checks(j, m, y, 0, d, 0, x, wP, sp.Rational(3, 2), sigs=(-1,), pen=False, b=0)
    print(" sigma = +1, s = 2, with penalty (b = 0)", flush=True)
    checks(j, m, y, 0, d, 0, x, wP, sp.Integer(2), sigs=(1,), pen=True, b=0)


def sec_B2():
    print("== [B2] odd m, E2 (y = 2j): j = 12+J, m = 3j+t, s = 4, b = -1", flush=True)
    for case in ("main", "edge A (delta = 0)", "edge B (n_I = n_lo)", "corner (delta = 0, n_I = 3)"):
        print(f" {case}", flush=True)
        if case == "main":
            RF.cancel = 8
            J, t, r1, r2 = init('J', 't', 'r1', 'r2')
        elif case.startswith("corner"):
            RF.cancel = 0
            J, t = init('J', 't')
        else:
            RF.cancel = 8 if case.startswith("edge B") else 0
            J, t, r = init('J', 't', 'r')
        j = J + 12
        m = 3 * j + t
        M = m + 1 + j
        dc = 2 * j * (j - 1) / (4 * m + 2 - 3 * j)

        def nhi(dl):
            return (2 * j + 1 + dl - (4 * m + 3) * dl / (2 * j)) / (1 - dl / (2 * j))

        def nlo(dl):
            return (3 + (4 * m + 3) * dl / (2 * j)) / (1 + dl / (2 * j))
        if case == "main":
            dl = dc / (1 + r1)
            nI = nhi(dl) - (nhi(dl) - nlo(dl)) * r2 / (1 + r2)
        elif case.startswith("edge A"):
            dl = RF.c(0)
            nI = 2 * j + 1 - (2 * j - 2) * r / (1 + r)
        elif case.startswith("edge B"):
            dl = dc / (1 + r)
            nI = nlo(dl)
        else:
            dl = RF.c(0)
            nI = RF.c(3)
        yP, yQ = j + dl / 2, j - dl / 2
        w = 4 * m + 3 - nI
        wP = w * yP / (2 * j)
        dP = 2 * M - wP - nI
        dQ = 2 * M - (w - wP) - nI
        checks(j, m, yP, yQ, dP, dQ, w, wP, sp.Integer(4))


def sec_B3():
    print("== [B3] odd m, E3 (n_I = 0, y = 4j - z): j = 6+J, m = 3j+t, s = 6, b = -1", flush=True)
    for case in ("main", "edge Delta = 0", "edge z = 0", "corner z = Delta = 0"):
        print(f" {case}", flush=True)
        if case == "main":
            RF.cancel = 8
            J, t, r1, r2 = init('J', 't', 'r1', 'r2')
            j = J + 6
            De = (2 * j - 3) / (1 + r2)
            z = (2 * j - 3 - De) / (1 + r1)
        elif case.startswith("corner"):
            RF.cancel = 0
            J, t = init('J', 't')
            j = J + 6
            De, z = RF.c(0), RF.c(0)
        else:
            RF.cancel = 0
            J, t, r = init('J', 't', 'r')
            j = J + 6
            if case == "edge Delta = 0":
                De, z = RF.c(0), (2 * j - 3) / (1 + r)
            else:
                z, De = RF.c(0), (2 * j - 3) / (1 + r)
        m = 3 * j + t
        M = m + 1 + j
        y = 4 * j - z
        x = 4 * m + 3 + 2 * j - y
        wP = (x + De) / 2
        dl = z * De / x
        yP, yQ = (y + dl) / 2, (y - dl) / 2
        dP = 2 * M - wP
        dQ = 2 * M - (x - wP)
        cert("y_Q - 1 > 0", yQ - 1)
        checks(j, m, yP, yQ, dP, dQ, x, wP, sp.Integer(6))


if __name__ == "__main__":
    set_idle()
    SECS = {"H": sec_H, "A1": sec_A1, "A2": sec_A2, "B1": sec_B1, "B2": sec_B2, "B3": sec_B3}
    which = sys.argv[1:] or list(SECS)
    for name in which:
        SECS[name]()
    print(f"all as expected: {all(ok for _, ok in RESULTS)}", flush=True)
