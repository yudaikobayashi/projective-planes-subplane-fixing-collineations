"""thm17_allY.py -- the case "all indices of type Y" for k = 2j - 1, j even (Theorem 1.7, paper Section 6.3).

Setting: h = j/2, m odd, mu = (m+1+j)/2, A = (m+1)I + 2T with T an oriented graph on v = 8mu-1-4h vertices,
all in- and out-degrees 2mu, T T^t = T^t T = mu I + mu J - (mu-h) S, S = T + T^t (Lemma 6.9).  h = 1 is
Section 5.4 of the paper.  eps = 2 sqrt(q) - 2(mu-h) - 1 with q = (mu-h)^2 + mu, eps < (4h-1)/(4(mu-h)+2).
The script checks:

 (A) Positive controls (j, m) = (2, 3) (T circulant on Z_19, connection set {8,10,12,13,15,18}) and
     (j, m) = (8, 3) (T circulant on Z_31, connection set {1,3,5,8,9,11,13,14,15,24,25,27}; n = 40, p = 37):
     A A^T = A^T A = nI + lam J, the formula for T T^t, normality of (mu-h)I + T, lambda_2(S) <= 1+eps,
     lambda_min(J-I-S) >= -2-eps, and at every vertex the local facts (a), (c), (d), (e) and inequality (C_h)
     of Lemma 6.10.  Expected: all True; the conclusions that need mu > 5h fail there (no contradiction).
 (B) Clique lemma: chi(-theta) = t(alpha+s-t) - theta alpha (alpha+s) and the two end values (sympy
     identities), compared with numerical eigenvalues (expected 0 mismatches); the end values at s = 24,
     eps = 1/5 are 0.072 and 3.872.
 (C) lambda_1(P_3) = sqrt 2, lambda_2(C_7) = 2cos(2pi/7) = 1.2470, lambda_2(S(3,3)) = (sqrt13-1)/2.
 (D) The conditions (i)-(iv) of Lemma 6.11, in exact rational arithmetic, for the three ranges of
     Lemma 6.12: h = 2, mu >= 14, z0 = 14, eps <= 7/50; h = 3, mu >= 18, z0 = 19, eps <= 11/62;
     h >= 4, mu >= 6h, z0 = 23, eps < 1/5 (checked for 4 <= h <= 200, 6h <= mu <= 6h+300, and by the
     polynomial identity below for all h, mu).  Expected: all True.
 (E) For each h = 1..15 the least mu0 such that the conditions hold (with the exact eps and the least
     possible z0) for all mu0 <= mu < 400.  Expected mu0 = 9, 14, 18, 22, 26, 31, 36, ...: h = 1 gives
     m >= 15 (Section 5.4); h = 2: m >= 23; h = 3: m >= 29 = 5j-1; h >= 4: below 5j-1.
 (F) Uniform form (h = 4+h', mu = 6h+t): (L(c0) - RHS) 2mu|R| and L'(c0) mu|R| are polynomials in h', t
     with non-negative coefficients (expected min coefficients 32 and 16).
 (G) k = 7 (j = 4): p = m^2+3m+11 for m = 19, 21 is composite (429, 515).
Usage: python thm17_allY.py        (requires numpy and sympy; under a minute)
"""
import math
from fractions import Fraction as Fr
try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # idle priority
except Exception:
    pass
import numpy as np
import sympy as sp


# ---------- (A) examples ----------
def example(j, m, v, Dset):
    h = j // 2
    mu = (m + 1 + j) // 2
    n = (m + 2) ** 2 + 2 * j - 1
    lam = 2 * m + 2 + 2 * j
    assert v == 4 * m + 3 + 2 * j == 8 * mu - 1 - 4 * h
    T = np.zeros((v, v), dtype=int)
    for i in range(v):
        for d in Dset:
            T[i, (i + d) % v] = 1
    A = (m + 1) * np.eye(v, dtype=int) + 2 * T
    I = np.eye(v, dtype=int)
    J = np.ones((v, v), dtype=int)
    ok = {}
    ok['AAt'] = bool((A @ A.T == n * I + lam * J).all() and (A.T @ A == n * I + lam * J).all())
    S = T + T.T
    ok['oriented'] = bool(S.max() == 1)
    ok['deg 2mu'] = bool((T.sum(0) == 2 * mu).all() and (T.sum(1) == 2 * mu).all())
    F = mu * I + mu * J - (mu - h) * S
    ok['TTt'] = bool((T @ T.T == F).all() and (T.T @ T == F).all())
    c = mu - h
    q = c * c + mu
    Mm = c * I + T
    ok['normal'] = bool((Mm @ Mm.T == q * I + mu * J).all() and (Mm.T @ Mm == q * I + mu * J).all())
    eps = 2 * math.sqrt(q) - 2 * c - 1
    ev = np.sort(np.linalg.eigvalsh(S.astype(float)))[::-1]
    ok['lam2(S)<=1+eps'] = bool(ev[1] <= 1 + eps + 1e-9)
    ok['eps formula'] = abs(eps - (4 * h - 1) / (2 * math.sqrt(q) + 2 * c + 1)) < 1e-12 and eps < (4 * h - 1) / (4 * c + 2)
    ok['lammin(J-I-S)>=-2-eps'] = bool(np.linalg.eigvalsh((J - I - S).astype(float)).min() >= -2 - eps - 1e-9)
    T2 = T @ T
    Rsz = 4 * mu - 2 - 4 * h
    loc, Cok, bip_all, deg1_all, maxint = True, True, True, True, 0
    for i in range(v):
        O = [w for w in range(v) if T[i, w]]
        In = [w for w in range(v) if T[w, i]]
        R = [w for w in range(v) if w != i and S[i, w] == 0]
        loc &= len(R) == Rsz
        Xr = {r: set(w for w in O if T[r, w]) for r in R}
        loc &= all(len(Xr[r]) == mu for r in R)                                   # (a)
        for r in R:
            for r2 in R:
                if r < r2 and S[r, r2]:
                    maxint = max(maxint, len(Xr[r] & Xr[r2]))
                    loc &= len(Xr[r] & Xr[r2]) <= h                                # (a)
        loc &= all(sum(T[o, w] for w in O) == h for o in O)                        # (c)
        loc &= all(sum(T[w, o] for w in In) == h for o in In)
        Gi = S[np.ix_(R, R)]
        for a, r in enumerate(R):
            loc &= Gi[a].sum() == 2 * mu - T2[i, r] - T2[r, i]                     # (d)
        cc = sum(T[a, b] for a in O for b in In)
        loc &= Gi.sum() // 2 == cc - 2 * mu * (1 + h)                              # (e)
        ss = sum(int(t) ** 2 for t in T2[i])
        loc &= ss == 4 * mu ** 3 + 2 * mu ** 2 - 4 * mu * h * (mu - h)
        L = Fr(cc * cc, 2 * mu) + Fr((4 * mu * mu - 2 * mu * h - cc) ** 2, Rsz) + 2 * mu * h * h
        Cok &= L <= ss                                                              # (C_h)
        deg1_all &= Gi.sum(1).max() <= 1
        col, bip = {}, True
        for s0 in range(len(R)):
            if s0 in col:
                continue
            col[s0] = 0
            st = [s0]
            while st:
                a = st.pop()
                for b in range(len(R)):
                    if Gi[a, b]:
                        if b not in col:
                            col[b] = 1 - col[a]
                            st.append(b)
                        elif col[b] == col[a]:
                            bip = False
        bip_all &= bip
    ok['local (a),(c),(d),(e)'] = bool(loc)
    ok['(C_h)'] = bool(Cok)
    print(f"   j={j} m={m} v={v} n={n} lam={lam} mu={mu} h={h} eps={eps:.4f} lambda2(S)={ev[1]:.4f} max|X_r & X_r'|={maxint}")
    print("     ", ok)
    print(f"      (conclusions needing mu > 5h) G_i bipartite for all i: {bip_all}; all degrees <= 1: {deg1_all}; mu > 5h: {mu > 5*h}")
    return all(ok.values())


def part_examples():
    print("== (A) positive controls")
    r1 = example(2, 3, 19, [8, 10, 12, 13, 15, 18])
    r2 = example(8, 3, 31, [1, 3, 5, 8, 9, 11, 13, 14, 15, 24, 25, 27])
    print("   all identities hold in both:", r1 and r2)


# ---------- (B) clique lemma, (C) small graphs ----------
def part_clique():
    s, t, e, x = sp.symbols('s t e x')
    Q = sp.Matrix([[0, t, 0], [1, t - 1, s - t], [0, t, s - t - 1]])
    chi = (x * sp.eye(3) - Q).det()
    th, al = 2 + e, 1 + e
    print("== (B) chi(-theta) identity:", sp.expand(chi.subs(x, -th) - (t * (al + s - t) - th * al * (al + s))) == 0)
    E3 = sp.expand(chi.subs(x, -th).subs(t, 3) - ((s + al) * (1 - 3 * e - e ** 2) - 9))
    E4 = sp.expand(chi.subs(x, -th).subs(t, s - 2) - (s * (1 - 2 * e - e ** 2) - (8 + 7 * e + 4 * e ** 2 + e ** 3)))
    print("   end values t=3, t=s-2:", E3 == 0, E4 == 0)
    bad = 0
    for S_ in (8, 12, 20, 24):
        for T_ in range(1, S_ + 1):
            H = np.ones((S_ + 1, S_ + 1)) - np.eye(S_ + 1)
            H[S_, :] = 0
            H[:, S_] = 0
            for a in range(T_):
                H[S_, a] = H[a, S_] = 1
            lmin = np.linalg.eigvalsh(H).min()
            for ee in (0.05, 0.15, 0.2, 0.3):
                val = float(chi.subs({x: -(2 + ee), s: S_, t: T_}))
                if (val > 0) != (lmin < -(2 + ee)):
                    bad += 1
    print("   chi(-theta) > 0  <=>  lambda_min < -theta: mismatches", bad)
    print("   end values at s=24, eps=1/5:", float(Fr(126, 5) * Fr(9, 25) - 9), float(24 * Fr(14, 25) - (8 + Fr(7, 5) + Fr(4, 25) + Fr(1, 125))))

    def lam2(adj):
        return np.sort(np.linalg.eigvalsh(np.array(adj, float)))[::-1][1]
    P3 = [[0, 1, 0], [1, 0, 1], [0, 1, 0]]
    C7 = [[1 if (a - b) % 7 in (1, 6) else 0 for b in range(7)] for a in range(7)]
    S33 = np.zeros((8, 8))
    S33[0, 1] = S33[1, 0] = 1
    for l in (2, 3, 4):
        S33[0, l] = S33[l, 0] = 1
    for l in (5, 6, 7):
        S33[1, l] = S33[l, 1] = 1
    print("== (C) lambda_1(P3) =", round(np.linalg.eigvalsh(np.array(P3, float)).max(), 6),
          " lambda_2(C7) =", round(lam2(C7), 6), " lambda_2(S(3,3)) =", round(lam2(S33), 6))


# ---------- conditions of Lemma 6.11 ----------
def f3(sv, ee):
    return (sv + 1 + ee) * (1 - 3 * ee - ee * ee) - 9


def f4(sv, ee):
    return sv * (1 - 2 * ee - ee * ee) - (8 + 7 * ee + 4 * ee * ee + ee ** 3)


C7 = 2 * math.cos(2 * math.pi / 7) - 1          # 0.24698


def L_conditions(mu, h):
    """L(c0) - RHS > 0 and L'(c0) > 0 at c0 = 4mu^2 - 6mu(1+h) (exact)."""
    Rs = 4 * mu - 2 - 4 * h
    c0 = 4 * mu * mu - 6 * mu * (1 + h)
    L = Fr(c0 * c0, 2 * mu) + Fr((4 * mu * mu - 2 * mu * h - c0) ** 2, Rs) + 2 * mu * h * h
    Lp = Fr(c0, mu) - Fr(2 * (4 * mu * mu - 2 * mu * h - c0), Rs)
    RHS = 4 * mu ** 3 + 2 * mu ** 2 - 4 * mu * h * (mu - h)
    return L - RHS > 0 and Lp > 0


def conditions(mu, h, z0, ebar):
    """(i)-(iv) of Lemma 6.11 with eps <= ebar (ebar rational, f3, f4 decreasing in eps)."""
    Rs = 4 * mu - 2 - 4 * h
    return {
        "(i) mu>5h, eps<2cos(2pi/7)-1": mu > 5 * h and float(ebar) < C7,
        "(ii) clique ends": f3(z0 + 1, ebar) > 0 and f4(z0 + 1, ebar) > 0 and z0 >= 6,
        "(iii) |R|-z0>2mu, |R|>=2z0-1": Rs - z0 > 2 * mu and Rs >= 2 * z0 - 1,
        "(iv) L conditions": L_conditions(mu, h),
    }


def part_lemma():
    print("== (D) Lemma 6.12: the three ranges")
    rng = []
    for mu in range(14, 1000):
        eb = Fr(7, 4 * (mu - 2) + 2)
        rng.append(all(conditions(mu, 2, 14, eb).values()) and eb <= Fr(7, 50))
    print("   h=2, 14 <= mu < 1000, z0=14:", all(rng), conditions(14, 2, 14, Fr(7, 50)))
    rng = []
    for mu in range(18, 1000):
        eb = Fr(11, 4 * (mu - 3) + 2)
        rng.append(all(conditions(mu, 3, 19, eb).values()) and eb <= Fr(11, 62))
    print("   h=3, 18 <= mu < 1000, z0=19:", all(rng), conditions(18, 3, 19, Fr(11, 62)))
    ok = True
    for h in range(4, 201):
        for mu in range(6 * h, 6 * h + 301):
            eb = Fr(4 * h - 1, 4 * (mu - h) + 2)
            ok &= eb < Fr(1, 5) and all(conditions(mu, h, 23, Fr(1, 5)).values())
    print("   h>=4, mu>=6h, z0=23, eps<1/5 (4 <= h <= 200, 6h <= mu <= 6h+300):", ok)
    print("   f3, f4 at (s, eps) = (15, 7/50), (20, 11/62), (24, 1/5):",
          [(round(float(f3(sv, eb)), 4), round(float(f4(sv, eb)), 4)) for sv, eb in ((15, Fr(7, 50)), (20, Fr(11, 62)), (24, Fr(1, 5)))])
    print("   the drop-the-positive-term bound 4mu^2-(26+20h)mu+16h^2+36h+18 at (h,mu)=(2,14),(3,18):",
          [4 * mu * mu - (26 + 20 * h) * mu + 16 * h * h + 36 * h + 18 for h, mu in ((2, 14), (3, 18))])


# ---------- (E) per-h thresholds ----------
def eps_exact(mu, h):
    c = mu - h
    return (4 * h - 1) / (2 * math.sqrt(c * c + mu) + 2 * c + 1)


def zmin(ee):
    for z in range(6, 400):
        if f3(z + 1, ee) > 0 and f4(z + 1, ee) > 0:
            return z
    return None


def all_ok(mu, h):
    ee = eps_exact(mu, h)
    z0 = zmin(ee)
    if z0 is None:
        return False, None
    Rs = 4 * mu - 2 - 4 * h
    ok = (mu > 5 * h and ee < C7 and Rs - z0 > 2 * mu and Rs >= 2 * z0 - 1 and mu >= 2 * h + 1
          and L_conditions(mu, h))
    return ok, z0


def part_thresholds():
    print("== (E) least mu0 with all conditions for mu0 <= mu < 400 (exact eps, least z0)")
    for h in range(1, 16):
        j = 2 * h
        mu0 = None
        for mu in range(399, 1, -1):
            if not all_ok(mu, h)[0]:
                mu0 = mu + 1
                break
        print(f"   h={h:2d} j={j:2d}: mu0={mu0:3d}  odd m >= {2*mu0-1-j:3d}  z0={all_ok(mu0, h)[1]}  5j-1={5*j-1}")


# ---------- (F) uniform ----------
def part_uniform():
    hh, tt = sp.symbols('hp t', nonnegative=True)
    H = 4 + hh
    MU = 6 * H + tt
    Rs = 4 * MU - 2 - 4 * H
    c0 = 4 * MU ** 2 - 6 * MU * (1 + H)
    L = c0 ** 2 / (2 * MU) + (4 * MU ** 2 - 2 * MU * H - c0) ** 2 / Rs + 2 * MU * H ** 2
    RHS = 4 * MU ** 3 + 2 * MU ** 2 - 4 * MU * H * (MU - H)
    P1 = sp.Poly(sp.expand(sp.cancel((L - RHS) * 2 * MU * Rs)), hh, tt)
    P2 = sp.Poly(sp.expand(sp.cancel((c0 / MU - 2 * (4 * MU ** 2 - 2 * MU * H - c0) / Rs) * MU * Rs)), hh, tt)
    print("== (F) uniform h >= 4, mu >= 6h: min coefficient of (L(c0)-RHS)2mu|R|:", min(P1.coeffs()),
          "; of L'(c0)mu|R|:", min(P2.coeffs()))


def part_primes():
    print("== (G) k = 7:", {m: (m * m + 3 * m + 11, sp.factorint(m * m + 3 * m + 11)) for m in (19, 21)})


if __name__ == "__main__":
    part_examples()
    part_clique()
    part_lemma()
    part_thresholds()
    part_uniform()
    part_primes()
