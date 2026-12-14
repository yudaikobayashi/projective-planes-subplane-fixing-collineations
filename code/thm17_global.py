"""thm17_global.py -- the global argument for rows of type X in Theorem 1.7(b) (paper, Section 6.4).

Setting (notation of the paper): k = 2j - 1, v = 4m+3+2j, lam = 2m+2+2j, M = m+1+j, all rows of type X or Y,
x X indices, y Y indices, kappa = 2j - 1, theta = kappa/(m+2) (called e or eps in the code), phi(c) = c/(c+theta)
(h in the code).  Classes of twins, partner graph H on the classes, class sizes c_C,
r_C = c_C - (sum of the neighbours' sizes), Psi = I - A_H + theta D^{-1} (positive semidefinite on 1-perp).
All tests are in exact rational arithmetic (fractions.Fraction).

 (A) y = 0 (Lemma 6.17): r_C = -kappa for every class, and Psi + eta J >= 0 with eta = (kappa-theta)/x.
     The star test at a class C* of largest size c*: a contradiction if (a0+eta)(1/W+eta) < (1-eta)^2,
     with a0 = 1+theta/c* and W = sum of phi over the neighbours of C*, bounded below by 2phi(kappa) for
     c* >= kappa and by (c*+kappa)phi(c*)/c* for c* < kappa.  Expected: for j = 2..40 the test closes for every
     3j <= m <= 5j-1 and fails for m = 3j-1.
 (B) y >= 1 (Lemmas 6.18-6.20): for every pair (y_P, y_Q) (j odd: y_Q = 0, 1 <= y_P <= 2j; j even:
     0 <= y_Q <= y_P <= 2j) the test of Lemma 6.20: weight bounds w0 >= x - coef*A (gamma*calA in the paper), w0 <= min(x, A(4j-y)/delta^2),
     the corrected star vector with s in {1/20, 2/20, ..., 4}, the 1/w0 term bounded with the lower bound of w0
     when its numerator F(s) is >= 0 and with the upper bound when F(s) < 0, and the Cauchy-Schwarz bound with
     the sum of the Y_P rows.  Prints, for j = 3..15, the least m_X (Proposition 6.21) such that (A) and (B) close for every
     m_X <= m <= 5j-1.  Expected m_X = 10, 16, 18, 24, 24, 32, 29, 40, 35, 47, 41, 55, 46 for j = 3, ..., 15.
     (Remark 6.22) Positive control of the method: at m = m_X - 1 the test fails (the failing pairs are printed).
 (C) Positive control for (A): the path P3 with class sizes (2kappa, 3kappa, 2kappa) satisfies r_C = -kappa
     exactly, and Psi + eta J (x = 7kappa) is positive semidefinite at the real point
     m = 3j - 2.5, where x = 4m+3+2j = 7kappa and this weight system is consistent: the y = 0 argument cannot
     go below m = 3j - 2.5.  Expected for j = 3, 5, 8, 12: eigenvalues 0 and two positive ones, PSD: True.
Usage: python thm17_global.py [jmax]       (requires numpy for (C) only; about two minutes)
"""
import sys
from fractions import Fraction as Fr
try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # idle priority
except Exception:
    pass

S_GRID = [Fr(i, 20) for i in range(1, 81)]


def y0_closed(j, m):
    """Lemma 6.17: True if the star test gives a contradiction for every possible largest class size."""
    k = 2 * j - 1
    x = 4 * m + 3 + 2 * j
    e = Fr(k, m + 2)
    eta = (k - e) / x
    h = lambda c: Fr(c) / (c + e)
    lim = (1 - eta) ** 2
    # c* >= kappa: a0 <= 1 + eps/kappa, W >= h(c*) + h(kappa) >= 2 h(kappa)
    if not (1 + e / k + eta) * (1 / (2 * h(k)) + eta) < lim:
        return False
    for c in range(1, k):                       # c* < kappa: h(c)/c decreasing, W >= (c*+kappa) h(c*)/c*
        a0 = 1 + e / c
        W = (c + k) * h(c) / c
        if not (a0 + eta) * (1 / W + eta) < lim:
            return False
    return True


def pairs(j):
    if j % 2:
        return [(a, 0) for a in range(1, 2 * j + 1)]
    return [(a, b) for a in range(1, 2 * j + 1) for b in range(0, a + 1)]


def y1_closed(j, m, yP, yQ, S=S_GRID):
    """Lemma 6.20 for one pair (y_P, y_Q): (True, reason) if a contradiction follows."""
    k = 2 * j - 1
    M = m + 1 + j
    y = yP + yQ
    d = yP - yQ
    x = 4 * m + 3 + 2 * j - y
    if x <= 0:
        return True, 'x<=0'
    if y > 4 * j:
        return True, 'y>4j'
    if yP == 2 * j and yQ < 2 * j:
        return True, 'sP=0'
    A = y * (2 * j + 1 + y) - 4 * yP * yQ       # >= n c0 (4j-y) + sum delta_K D_K
    if A < 0:
        return True, 'A<0'
    coef = Fr(0)                                  # weight outside K0 per unit of A
    if y <= 2 * j:
        coef = max(coef, Fr(1, 4 * j - y))        # classes without partner
    dm = y if y <= 2 * j else 4 * j - y           # largest |delta'| of another non-trivial component
    if y < 4 * j and Fr(dm * dm) >= Fr(k * (4 * j - y) * (m + 1), m + 2):
        coef = max(coef, Fr(m + 2, k * (m + 1)))
    w0lb = x - coef * A
    if w0lb <= 0:
        return False, 'w0lb<=0'
    w0ub = Fr(x)
    if d > 0 and y < 4 * j:
        w0ub = min(w0ub, Fr(A * (4 * j - y), d * d))
    if w0ub < w0lb:
        return True, 'w0 range empty'
    if d >= k:
        return False, 'delta>=kappa'
    e = Fr(k, m + 2)
    Acoef = k - e + (Fr(d * d, 4 * j - y) if y < 4 * j else 0)
    rho = Fr(2 * j - yQ, 4 * j - y) if y < 4 * j else None
    h = lambda c: Fr(c) / (c + e)
    for side in ('P', 'Q'):
        kp = k - d if side == 'P' else k + d
        sg = 1 if side == 'P' else -1
        cases = [(1 + e / kp, 2 * h(kp), 'c*>=kp')] + [(1 + e / c, (c + kp) * h(c) / c, c) for c in range(1, kp)]
        for a0, W, lab in cases:
            ok = False
            for s in S:
                B = Acoef * (1 + s) ** 2 - 2 * d * (1 + s) * sg * (1 - s)
                wt = B / w0lb if B >= 0 else B / w0ub          # upper bound of B/w0
                ub = a0 + s * s / W - 2 * s + wt
                pen = Fr(0)
                if rho is not None and yP > 0:
                    t = (1 + s) * rho
                    bP = (1 - t) if side == 'P' else (s - t)
                    sa = (1 + t) if side == 'P' else (s + t)
                    val = (M - j) * abs(bP) - sa
                    if val > 0:
                        pen = 2 * yP * val * val / ((m + 2) * M * (yP + 1))
                if ub < pen:
                    ok = True
                    break
            if not ok:
                return False, f'star {side} c*={lab}'
    return True, 'star'


def x_closed(j, m):
    """No matrix with x >= 1 for these j, m (3j <= m), by Lemmas 6.17 and 6.20."""
    if m < 3 * j:
        return False
    return y0_closed(j, m) and all(y1_closed(j, m, a, b)[0] for a, b in pairs(j))


def m_x(j):
    top = 5 * j - 1
    m0 = top + 1
    for m in range(top, 3 * j - 1, -1):
        if not x_closed(j, m):
            break
        m0 = m
    return m0


def part_y0():
    print("== (A) y = 0: star test (Lemma 6.17), j = 2..40")
    bad = [(j, m) for j in range(2, 41) for m in range(3 * j, 5 * j) if not y0_closed(j, m)]
    opens = [j for j in range(2, 41) if not y0_closed(j, 3 * j - 1)]
    print("   closes for every 3j <= m <= 5j-1:", bad == [], bad[:5])
    print("   fails at m = 3j-1 for j =", "all 2..40" if opens == list(range(2, 41)) else opens)


def part_y1(jmax):
    print("== (B) y >= 1 (Lemma 6.20) together with (A): least m_X with x = 0 for all m_X <= m <= 5j-1")
    res = []
    for j in range(3, jmax + 1):
        m0 = m_x(j)
        res.append(m0)
        last = m0 - 1
        fails = []
        if last >= 3 * j:
            if not y0_closed(j, last):
                fails.append('y0')
            fails += [(a, b, why) for a, b in pairs(j) for ok, why in [y1_closed(j, last, a, b)] if not ok]
        print(f"   j={j:2d} (k={2*j-1:2d}): m_X = {m0:2d} (3j = {3*j}, 5j-1 = {5*j-1}); "
              f"control m = {last}: fails for {fails[:4]}", flush=True)
    print("   m_X for j = 3..%d:" % jmax, res)


def part_p3():
    import numpy as np
    print("== (C) positive control: P3 with class sizes (2kappa, 3kappa, 2kappa), x = 7kappa")
    for j in (3, 5, 8, 12):
        k = 2 * j - 1
        c = np.array([2 * k, 3 * k, 2 * k], float)
        A = np.array([[0, 1, 0], [1, 0, 1], [0, 1, 0]], float)
        assert np.allclose(c - A @ c, -k)
        m = 3 * j - 2.5                           # x = 4m+3+2j = 7 kappa exactly here
        eps = k / (m + 2)
        eta = (k - eps) / (7 * k)
        Q = np.eye(3) - A + eps * np.diag(1 / c) + eta * np.ones((3, 3))
        ev = np.linalg.eigvalsh(Q)
        print(f"   j={j}: r = -kappa: True; m = {m}: eigenvalues of Q {np.round(ev, 4)}, PSD: {ev.min() > -1e-9}")


if __name__ == "__main__":
    jmax = int(sys.argv[1]) if len(sys.argv) > 1 else 15
    part_y0()
    part_y1(jmax)
    part_p3()
