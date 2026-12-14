"""thm16_allY.py -- the case "all indices of type Y" in the proof of Theorem 1.6 (paper, Section 5.4).

Setting: n = (m+2)^2 + 3, lam = 2m+6, m odd, every index of type Y.  Then A = (m+1)I + 2T with T the
adjacency matrix of an oriented graph, all in- and out-degrees 2mu where mu = (m+3)/2, v = 8mu - 5, and
T T^t = T^t T = mu I + mu J - (mu-1) S, S = T + T^t (Lemma 5.14).  The proof (Lemmas 5.15-5.19) shows
that no such T exists for mu >= 9, i.e. m >= 15.

 (A) Positive control m = 3 (mu = 3): T = circulant on Z_19 with connection set {8,10,12,13,15,18}.
     A = 4I + 2T satisfies A A^T = A^T A = 28I + 12J, so the bound on mu cannot be dropped entirely.
     All identities used in the proof are checked at every vertex (Lemma 5.14, the spectral bounds of
     Lemma 5.15, Lemma 5.16(a), (c), (d), (e) including inequality (C) and the identity behind it),
     and the conclusions that need mu >= 6 or mu >= 9 indeed fail here: G_i has odd cycles and vertices
     of degree >= 2.  Expected: every assertion passes.
 (B) Clique lemma (Lemma 5.17): for the graph K_s plus one vertex joined to t vertices of K_s, the least
     eigenvalue is >= -2-eps exactly when t(1+eps+s-t) <= (2+eps)(1+eps)(1+eps+s) (compared with numpy
     eigenvalues); for 9 <= mu <= 2000, every s >= 12 and every 3 <= t <= s-2 the least eigenvalue is
     < -2-eps.  Expected: 0 mismatches, 0 violations; s0 (least s from which on 3 <= t <= s-2 is excluded)
     is 12 at mu = 9 (printed for mu <= 25).
 (C) Lemma 5.18 (mu >= 9): the inequality 4mu-17 > 2mu of case II, the minimum number of edges in the last
     subcase (by enumeration of a, b), and inequality (C) for every integer c in [4mu^2-12mu, 4mu^2-2mu].
     Expected: all hold for 9 <= mu <= 1000 and fail for mu = 6, 7, 8.
 (D) Small spectra used in Lemmas 5.15, 5.16 and 5.18: lambda_1(P_3) = sqrt 2, lambda_2(C_7), lambda_2 of the
     double star S(3,3), and eps(mu) = 2 sqrt(mu^2-mu+1) - (2mu-1).
Usage: python thm16_allY.py        (requires numpy and sympy; seconds)
"""
import itertools
import math
import random
import numpy as np
import sympy as sp
try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # idle priority
except Exception:
    pass


def eps(mu):
    return 2*math.sqrt(mu*mu - mu + 1) - (2*mu - 1)


print("(0) symbolic identities")
M = sp.symbols('mu', positive=True)
q = M**2 - M + 1
print("    4q - (2mu-1)^2 = 3:", sp.expand(4*q - (2*M - 1)**2) == 3)
print("    row identity of Lemma 5.16(e): 2mu^2 + 4mu^3 - (mu-1)*4mu = 4mu^3 - 2mu^2 + 4mu:",
      sp.expand(2*M**2 + 4*M**3 - (M - 1)*4*M - (4*M**3 - 2*M**2 + 4*M)) == 0)
L0 = (4*M**2 - 12*M)**2/(2*M) + (10*M)**2/(4*M - 6) + 2*M
print("    (C) at c = 4mu^2-12mu minus right side >= mu(4mu^2-46mu+95):",
      all(L0.subs(M, k) - (4*k**3 - 2*k**2 + 4*k) >= k*(4*k*k - 46*k + 95) for k in range(2, 500)),
      "; roots of 4mu^2-46mu+95:", [round(float(r), 3) for r in sp.solve(4*M**2 - 46*M + 95, M)])

print("(A) positive control m = 3, Z_19, connection set {8,10,12,13,15,18}")
v, Dset, m = 19, {8, 10, 12, 13, 15, 18}, 3
mu = (m + 3)//2
T = np.zeros((v, v), dtype=int)
for i in range(v):
    for d in Dset:
        T[i, (i + d) % v] = 1
I = np.eye(v, dtype=int)
J = np.ones((v, v), dtype=int)
A = (m + 1)*I + 2*T
n, lam = (m + 2)**2 + 3, 2*m + 6
assert (A @ A.T == n*I + lam*J).all() and (A.T @ A == n*I + lam*J).all()
assert (T.sum(0) == 2*mu).all() and (T.sum(1) == 2*mu).all() and T.trace() == 0
S = T + T.T
assert S.max() == 1                                   # no 2-cycles
assert (T @ T.T == mu*I + mu*J - (mu - 1)*S).all() and (T.T @ T == mu*I + mu*J - (mu - 1)*S).all()
N = J - I - S
e = eps(mu)
evS = np.sort(np.linalg.eigvalsh(S))
evN = np.sort(np.linalg.eigvalsh(N))
assert evS[-2] <= 1 + e + 1e-9 and evN[0] >= -2 - e - 1e-9
print(f"    A A^T = A^T A = 28I + 12J: True; eps = {e:.4f}; lambda_2(G_T) = {evS[-2]:.4f} <= 1+eps; "
      f"lambda_min(N) = {evN[0]:.4f} >= -2-eps")
T2 = T @ T
maxdeg, odd_cycle, cs = 0, False, set()
for i in range(v):
    O = [j for j in range(v) if T[i, j]]
    In = [j for j in range(v) if T[j, i]]
    R = [j for j in range(v) if j != i and S[i, j] == 0]
    assert len(O) == len(In) == 2*mu and len(R) == 4*mu - 6
    assert all(sum(T[o, o2] for o2 in O) == 1 for o in O)      # out-degree 1 inside O_i
    assert all(sum(T[j2, j] for j2 in In) == 1 for j in In)    # in-degree 1 inside I_i
    assert sum(S[a, b] for a, b in itertools.combinations(O, 2)) == 2*mu
    assert int((T2[i]**2).sum()) == 4*mu**3 - 2*mu**2 + 4*mu     # row identity behind (C)
    assert int((T2[:, i]**2).sum()) == 4*mu**3 - 2*mu**2 + 4*mu  # column version
    c = int(sum(T[o, j] for o in O for j in In))
    cs.add(c)
    assert sum(T2[i, o] for o in O) == 2*mu and sum(T2[i, j] for j in In) == c and T2[i, i] == 0
    assert sum(T2[i, r] for r in R) == 4*mu**2 - 2*mu - c == sum(T2[r, i] for r in R)
    G = {r: [r2 for r2 in R if S[r, r2]] for r in R}
    for r in R:
        assert len(G[r]) == 2*mu - T2[i, r] - T2[r, i]              # Lemma 5.16(d)
        maxdeg = max(maxdeg, len(G[r]))
        Xr = {o for o in O if T[r, o]}
        assert len(Xr) == mu
        for r2 in G[r]:
            assert len(Xr & {o for o in O if T[r2, o]}) <= 1         # Lemma 5.16(a)
    assert sum(len(x) for x in G.values())//2 == c - 4*mu
    assert c*c/(2*mu) + (4*mu**2 - 2*mu - c)**2/(4*mu - 6) + 2*mu <= 4*mu**3 - 2*mu**2 + 4*mu + 1e-9   # (C)
    col = {}
    for s0 in R:                                                       # 2-colouring of G_i
        if s0 in col:
            continue
        col[s0] = 0
        st = [s0]
        while st:
            a = st.pop()
            for b in G[a]:
                if b not in col:
                    col[b] = 1 - col[a]
                    st.append(b)
                elif col[b] == col[a]:
                    odd_cycle = True
    rng = random.Random(i)                                             # induced subgraphs of N
    for _ in range(100):
        perm = R[:]
        rng.shuffle(perm)
        Z = []
        for a in perm:
            if all(S[a, z] == 0 for z in Z):
                Z.append(a)
        for r in R:
            if r not in Z:
                K = [i] + Z + [r]
                assert np.linalg.eigvalsh(N[np.ix_(K, K)])[0] >= -2 - e - 1e-9
print(f"    all identities hold at all 19 vertices; c_i = {sorted(cs)}")
print(f"    conclusions that need larger mu fail here, as they must: max degree of G_i = {maxdeg} (>= 2), "
      f"odd cycle in some G_i: {odd_cycle}")

print("(B) clique lemma")


def lmin_full(s, t):
    Mx = np.ones((s + 1, s + 1)) - np.eye(s + 1)
    Mx[s, :] = 0
    Mx[:, s] = 0
    Mx[s, :t] = 1
    Mx[:t, s] = 1
    return np.linalg.eigvalsh(Mx)[0]


def allowed(s, t, ep):
    return t*(1 + ep + s - t) <= (2 + ep)*(1 + ep)*(1 + ep + s)


mism = 0
for mu_ in (3, 6, 9, 20, 100):
    ep = eps(mu_)
    for s in range(3, 40):
        for t in range(1, s + 1):
            if (lmin_full(s, t) >= -2 - ep - 1e-9) != allowed(s, t, ep):
                mism += 1
print("    closed form vs eigenvalues, mismatches:", mism)


def s0(mu_):
    ep = eps(mu_)
    bad = [s for s in range(5, 4*mu_ + 1) if any(allowed(s, t, ep) for t in range(3, s - 1))]
    return max(bad) + 1 if bad else 5


print("    s0 for mu = 3..25:", {k: s0(k) for k in range(3, 26)})
viol = sum(1 for mu_ in range(9, 2001) for s in range(12, 4*mu_ + 1)
           if allowed(s, 3, eps(mu_)) or allowed(s, s - 2, eps(mu_)))
print("    9 <= mu <= 2000, s >= 12, t = 3 and t = s-2 (the ends; the left side is concave in t), "
      "violations:", viol)
ep9 = 3/34
print(f"    uniform bound eps < 3/(4mu-2) <= 3/34 for mu >= 9: {all(eps(k) < 3/(4*k - 2) <= ep9 for k in range(9, 5000))};"
      f" s = 12 at eps = 3/34: t=3 excluded {not allowed(12, 3, ep9)}, t=s-2 excluded {not allowed(12, 10, ep9)}")

print("(C) Lemma 5.18 conditions")


def c7p(mu_, c):
    return c*c/(2*mu_) + (4*mu_*mu_ - 2*mu_ - c)**2/(4*mu_ - 6) + 2*mu_


fails = []
for mu_ in range(6, 1001):
    caseII = 4*mu_ - 17 > 2*mu_ and 4*mu_ - 17 > 8
    best = math.inf
    for a in range(0, 4*mu_):
        b = 4*mu_ - 6 - a                                   # kappa = 0: a + b = 4mu-6, a, b <= 2mu+1
        if 0 <= b and a <= 2*mu_ + 1 and b <= 2*mu_ + 1:
            best = min(best, (a - 1)*(b - 1))
        for bb in (4*mu_ - 7 - a, 4*mu_ - 8 - a):           # kappa = 1: a + b in {4mu-8, 4mu-7}, a, b <= 2mu
            if 0 <= bb and a <= 2*mu_ and bb <= 2*mu_:
                best = min(best, a*bb)
    edges = best >= 4*mu_*mu_ - 16*mu_
    rhs = 4*mu_**3 - 2*mu_**2 + 4*mu_
    c7 = all(c7p(mu_, c) > rhs for c in range(4*mu_*mu_ - 12*mu_, 4*mu_*mu_ - 2*mu_ + 1))
    if not (caseII and edges and c7):
        fails.append((mu_, caseII, edges, c7))
    if mu_ in (6, 7, 8, 9, 10, 20, 100, 1000):
        print(f"    mu={mu_:4d} m={2*mu_-3:4d}: case II {caseII}, min edges {best} >= 4mu^2-16mu {edges}, "
              f"(C) violated for all c >= 4mu^2-12mu {c7}")
print("    mu in [6,1000] where a condition fails (mu, caseII, edges, (C)):", fails)

print("(D) small spectra")


def adjm(edges, k):
    Mx = np.zeros((k, k))
    for a, b in edges:
        Mx[a, b] = Mx[b, a] = 1
    return Mx


l_p3 = np.linalg.eigvalsh(adjm([(0, 1), (1, 2)], 3))[-1]
l_c7 = np.sort(np.linalg.eigvalsh(adjm([(k, (k + 1) % 7) for k in range(7)], 7)))[-2]
l_s33 = np.sort(np.linalg.eigvalsh(adjm([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7)], 8)))[-2]
print(f"    lambda_1(P_3) = {l_p3:.4f}; lambda_2(C_7) = {l_c7:.4f} = 2cos(2pi/7); "
      f"lambda_2(S(3,3)) = {l_s33:.4f} = (sqrt13-1)/2")
print(f"    eps(3) = {eps(3):.4f}, eps(6) = {eps(6):.4f}, eps(9) = {eps(9):.4f}; eps decreasing: "
      f"{all(eps(k + 1) < eps(k) for k in range(1, 5000))}")
print("done")
