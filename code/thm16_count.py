"""thm16_count.py -- the counting step and the final inequality in the proof of Theorem 1.6 (paper, Section 5).

Setting: m >= 12, v = 4m+7, K = 3m+7, lam = 2m+6, all rows and columns of type X or Y, normal form A = D + B.
x, y = numbers of X and Y indices (x + y = 4m+7); e = number of arrows between Y indices;
p(l), q(l) = numbers of X in- and out-neighbours of an X index l; n_k = #{X l : p(l) = k}, x_k = #{X l : q(l) = k};
gamma_w, beta_w = numbers of Y in- and out-neighbours of a Y index w;  b = (m+3)y - e.

 (1) sympy re-derivation (Lemma 5.7):
       2 n_1 = (m+3) y (3-y) + (2m-2) e + 2 sum gamma^2,   2 x_1 = same with beta,
     from the double count sum_{w in Y} sum_{u in X} s_w(u) = sum_{w in Y} sum_{l in N+(w)} c(l);
     then "no path of two arrows inside X" (x <= n_0 + x_0) is equivalent to
       2 m e + sum(gamma^2 + beta^2) <= (m+3) y^2 - (m+1) y - 8m - 14,
     and for even m (e = C(y,2), beta_w + gamma_w = y-1) LHS - RHS >= f(y) + 8m + 14 with
     f(y) = y(y-1)^2/2 - 3y^2 + y, whose minimum over the integers y >= 0 is f(5) = -30.
 (2) Numerical scan: even m in [12, 200], every y in [0, 4m+7], with the exact minimum of sum(gamma^2+beta^2)
     over tournaments (scores as equal as possible).  Expected: no (m, y) satisfies the inequality.
 (3) Positive control (m = 3, outside the theorem; p = 25 is not prime): the matrix A = 4I + 2T, T the circulant
     on Z_19 with connection set {8,10,12,13,15,18}, satisfies A A^T = A^T A = 28I + 12J (lam = 2m+6 = 12).
     All its indices are of type Y; Y indices are not a tournament (m odd); the identity holds and the
     inequality holds with equality.  So the inequality is attained by a real matrix, and the parity of m
     (tournament property) is what excludes the even case.
 (4) The even m >= 12 for which p = m^2+3m+7 is prime, n mod 4, and the Bruck-Ryser test for n and for m.
Usage: python thm16_count.py      (requires sympy)
"""
import itertools
import sympy as sp
try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # idle priority
except Exception:
    pass

print("(1) symbolic derivation")
m, y, e, Qg, Qb, n0, n1, x0, x1 = sp.symbols('m y e Qg Qb n0 n1 x0 x1')
x = 4*m + 7 - y
b = (m + 3)*y - e
# left side: s_w(u) = 1 if w -> u, 2 if u -> w, m+3 otherwise; |N+_X(w)| = m+3-beta_w, |N-_X(w)| = m+3-gamma_w,
# summed over w in Y with sum beta = sum gamma = e
lhs = (3*(m + 3)*y - e) - 2*e + (m + 3)*(x*y - 2*(m + 3)*y + 2*e)
# right side: X column l with p(l)=k has c(l) = 2m+1+2k and 2-k in-arrows from Y; Y column l has c(l) = 2(m+3-gamma_l)
rhs = 2*(2*m + 1)*n0 + (2*m + 3)*n1 + 2*(m + 3)*e - 2*Qg
sol = sp.solve([sp.Eq(lhs, rhs), sp.Eq(b, 2*n0 + n1)], [n0, n1], dict=True)[0]
claim_n1 = ((m + 3)*y*(3 - y) + (2*m - 2)*e + 2*Qg) / 2
print("    2 n_1 identity:", sp.simplify(sol[n1] - claim_n1) == 0)
n0v = sp.simplify(sol[n0])
x1v = claim_n1.subs(Qg, Qb)                 # transpose: gamma <-> beta, p <-> q
x0v = (b - x1v) / 2
slack = sp.expand(2*(n0v + x0v - x))        # no 2-path  <=>  slack >= 0
target = sp.expand((m + 3)*y**2 - (m + 1)*y - 8*m - 14 - 2*m*e - (Qg + Qb))
print("    x <= n_0 + x_0  <=>  2me + sum(g^2+b^2) <= (m+3)y^2-(m+1)y-8m-14:", sp.simplify(slack - target) == 0)
ev = sp.expand(2*m*(y*(y - 1)/2) + y*(y - 1)**2/2 - ((m + 3)*y**2 - (m + 1)*y - 8*m - 14))
f = sp.expand(y*(y - 1)**2/2 - 3*y**2 + y)
print("    even m, LHS - RHS >= f(y) + 8m + 14:", sp.simplify(ev - (f + 8*m + 14)) == 0)
vals = [(t, f.subs(y, t)) for t in range(0, 12)]
print("    f(y), y = 0..11:", [int(v) for _, v in vals])
print("    f increasing for y >= 6 (f' = 3y^2/2 - 8y + 3/2 > 0):", all(sp.diff(f, y).subs(y, t) > 0 for t in range(6, 200)),
      "; min f =", min(v for _, v in vals), "at y =", [t for t, v in vals if v == min(w for _, w in vals)])


def min_sq(yy):
    """Exact minimum of sum(gamma^2 + beta^2) over tournaments on yy vertices (scores as equal as possible)."""
    if yy == 0:
        return 0
    E = yy*(yy - 1)//2
    q, r = divmod(E, yy)
    sc = [q + 1]*r + [q]*(yy - r)
    return sum(s*s + (yy - 1 - s)**2 for s in sc)


print("(2) even m in [12,200], all y in [0,4m+7]")
surv = [(mm, yy) for mm in range(12, 201, 2) for yy in range(0, 4*mm + 8)
        if 2*mm*(yy*(yy - 1)//2) + min_sq(yy) <= (mm + 3)*yy*yy - (mm + 1)*yy - 8*mm - 14]
print("    surviving (m, y):", surv)

print("(3) positive control m = 3, v = 19")
mm, vv, lam, nn = 3, 19, 12, 28
Dset = {8, 10, 12, 13, 15, 18}
T = [[1 if (j - i) % vv in Dset else 0 for j in range(vv)] for i in range(vv)]
A = [[(mm + 1 if i == j else 0) + 2*T[i][j] for j in range(vv)] for i in range(vv)]
ok = all(sum(A[i][k]*A[j][k] for k in range(vv)) == nn*(i == j) + lam for i in range(vv) for j in range(vv)) and \
     all(sum(A[k][i]*A[k][j] for k in range(vv)) == nn*(i == j) + lam for i in range(vv) for j in range(vv))
print("    A A^T = A^T A = 28I + 12J:", ok, "; row sums:", sorted({sum(r) for r in A}), "(K = 3m+7 = 16)")
print("    every row of type Y = (m+1, 2^(m+3)) = (4, 2^6):", all(sorted(r, reverse=True)[:7] == [4] + [2]*6 and sum(r) == 16 for r in A))
ee = sum(T[i][j] for i in range(vv) for j in range(vv))
gam = [sum(T[i][j] for i in range(vv)) for j in range(vv)]
bet = [sum(T[i][j] for j in range(vv)) for i in range(vv)]
nonadj = sum(1 for i, j in itertools.combinations(range(vv), 2) if T[i][j] == 0 and T[j][i] == 0)
print(f"    y = {vv}, x = 0, e = {ee}, non-adjacent Y pairs = {nonadj} (so not a tournament)")
idv = (mm + 3)*vv*(3 - vv) + (2*mm - 2)*ee + 2*sum(g*g for g in gam)
print("    identity: 2 n_1 = 0 =", idv)
L = 2*mm*ee + sum(g*g + c*c for g, c in zip(gam, bet))
R = (mm + 3)*vv*vv - (mm + 1)*vv - 8*mm - 14
print(f"    inequality: LHS = {L}, RHS = {R}, holds: {L <= R}, equality: {L == R}")


def br_excludes(N):
    """Bruck-Ryser: N = 1, 2 mod 4 and N not a sum of two squares."""
    if N % 4 not in (1, 2):
        return False
    return any(pr % 4 == 3 and ex % 2 for pr, ex in sp.factorint(N).items())


print("(4) even m in [12,100] with p = m^2+3m+7 prime")
for mm in range(12, 101, 2):
    pp = mm*mm + 3*mm + 7
    if sp.isprime(pp):
        nn = (mm + 2)**2 + 3
        print(f"    m={mm:3d} n={nn:5d} p={pp:5d}  n mod 4 = {nn % 4}  BR excludes order n: {br_excludes(nn)}"
              f"  BR excludes order m: {br_excludes(mm)}  m prime power: {len(sp.factorint(mm)) == 1}")
