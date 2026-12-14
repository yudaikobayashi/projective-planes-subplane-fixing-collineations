"""thm16_count.py -- the counting step of the proof of Theorem 1.6 (paper, Sections 5.2 and 5.3).

Setting: m >= 12, v = 4m+7, K = 3m+7, lam = 2m+6, every row and column of type X or Y, normal form A = D + B.
x, y = numbers of X and Y indices (x + y = 4m+7); e = number of arrows between Y indices;
p(l), q(l) = numbers of X in- and out-neighbours of an X index l; n_k = #{X l : p(l) = k}, x_k = #{X l : q(l) = k};
for a Y index w: beta_w, gamma_w = numbers of Y out- and in-neighbours, f_w = y-1-beta_w-gamma_w,
S+_w = sum of gamma over the Y out-neighbours of w, P_w = #{X l : w -> l, p(l) = 1};  b = (m+3)y - e;
F = y(y-1) - 2e;  Q = sum(beta^2 + gamma^2).

 (1) sympy re-derivation (Lemmas 5.8 and 5.9):
       2 P_w = (m+3)(3-y) + (m-3) beta_w + (m+1) gamma_w + 2 S+_w = (2-f_w) m + 3(3-y) - 3 beta_w + gamma_w + 2 S+_w,
     from the double count of sum_{u in X} sum_{l : w -> l} B_ul; summed over w this gives
       2 n_1 = (m+3) y (3-y) + (2m-2) e + 2 sum gamma^2   (and 2 x_1 with beta);
       4 n_2 = m(16-4y+F) + 5y^2-21y+28-2F - 2 sum gamma^2;
     "no path of two arrows inside X" (x <= n_0 + x_0) is equivalent to
       (Pi)  2me + Q <= (m+3)y^2 - (m+1)y - 8m - 14   <=>   m(8-F) + Q <= 3y^2 - y - 14.
 (2) Lemma 5.11 (y not in {5,6,7}), numerically for 12 <= m <= 401 and 0 <= y <= 2m+2: the conditions
       0 <= e <= C(y,2);  e >= (m+5)y - 8m - 14  (b <= 2x);  n_1 + x_1 >= 0 with Q <= 2e(y-1);
       (Pi) with Q >= 2e^2/y
     leave only y = 5, 6, 7 (for every m) and y = 4 for m = 12 (this is why Lemma 5.11 assumes m >= 13).
 (3) Remark 5.13 (even m: the arrows between Y indices form a tournament): LHS - RHS of (Pi) >= psi(y) + 8m + 14,
     psi(y) = y(y-1)^2/2 - 3y^2 + y, min over the integers y >= 0 is psi(5) = -30; numerical scan for even
     12 <= m <= 200 and all y with the exact minimum of Q over tournaments.  Expected: no (m, y) survives.
 (4) Positive control (m = 3, outside the theorem; p = 25 is not prime): A = 4I + 2T, T the circulant on Z_19 with
     connection set {8,10,12,13,15,18}, satisfies A A^T = A^T A = 28I + 12J (lam = 2m+6 = 12).  All its indices
     are of type Y and the Y indices are not a tournament; the identity for 2 n_1 holds and (Pi) holds with
     equality (x = 0).
 (5) The m in [12, 100] for which p = m^2+3m+7 is prime, n mod 4, and the Bruck-Ryser test for n and for m.
Usage: python thm16_count.py      (requires sympy; seconds)
"""
import itertools
import sympy as sp
try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # idle priority
except Exception:
    pass

print("(1) symbolic derivation")
m, y, e, F, Qg, Qb, bw, gw, Sp, P = sp.symbols('m y e F Qg Qb beta gamma Splus P')
x = 4*m + 7 - y
# fixed Y index w.  Left: by Lemma 5.3(b), sum_{l: w->l} B_ul = 1 if w -> u, 2 if u -> w, m+3 otherwise;
# w has m+3-beta out- and m+3-gamma in-neighbours among the X indices.
lhs = 1*(m + 3 - bw) + 2*(m + 3 - gw) + (m + 3)*(x - 2*(m + 3) + bw + gw)
# right: an X out-neighbour l of w has p(l) <= 1 and column sum 2m+1+2p(l) over the X rows;
# a Y out-neighbour l has column sum 2(m+3-gamma_l) over the X rows.
rhs = (2*m + 1)*(m + 3 - bw) + 2*P + 2*(m + 3)*bw - 2*Sp
twoP = sp.expand(2*sp.solve(sp.Eq(lhs, rhs), P)[0])
print("    2P_w = (m+3)(3-y) + (m-3)beta + (m+1)gamma + 2S+:",
      sp.simplify(twoP - ((m + 3)*(3 - y) + (m - 3)*bw + (m + 1)*gw + 2*Sp)) == 0)
fw = y - 1 - bw - gw
print("    2P_w = (2-f_w)m + 3(3-y) - 3beta + gamma + 2S+:",
      sp.simplify(twoP - ((2 - fw)*m + 3*(3 - y) - 3*bw + gw + 2*Sp)) == 0)
# sum over w: sum beta = sum gamma = e, sum S+ = sum gamma^2, sum P_w = n_1
twon1 = (m + 3)*y*(3 - y) + (m - 3)*e + (m + 1)*e + 2*Qg
print("    sum_w 2P_w = (m+3)y(3-y) + (2m-2)e + 2 sum gamma^2:",
      sp.simplify(twon1 - ((m + 3)*y*(3 - y) + (2*m - 2)*e + 2*Qg)) == 0)
b = (m + 3)*y - e
four_n2 = 4*x - 2*b - twon1          # n_2 = x - n_0 - n_1 and 2n_0 = b - n_1
eF = (y*(y - 1) - F)/2
print("    4n_2 = m(16-4y+F) + 5y^2-21y+28-2F-2 sum gamma^2:",
      sp.simplify(four_n2.subs(e, eF) - (m*(16 - 4*y + F) + 5*y**2 - 21*y + 28 - 2*F - 2*Qg)) == 0)
twox1 = twon1.subs(Qg, Qb)
slack = 2*b - twon1/2 - twox1/2 - 2*x  # 2x <= 2n_0 + 2x_0 = 2b - n_1 - x_1
print("    no X-path <=> 2me + Q <= (m+3)y^2-(m+1)y-8m-14:",
      sp.simplify(slack - ((m + 3)*y**2 - (m + 1)*y - 8*m - 14 - 2*m*e - Qg - Qb)) == 0)
print("    the same <=> m(8-F) + Q <= 3y^2-y-14:",
      sp.simplify(slack.subs(e, eF) - (3*y**2 - y - 14 - m*(8 - F) - Qg - Qb)) == 0)

print("(2) Lemma 5.11: y outside {5,6,7}, 12 <= m <= 401, 0 <= y <= 2m+2")
surv = {}
for mm in range(12, 402):
    for yy in range(0, 2*mm + 3):
        for ee in range(max(0, (mm + 5)*yy - 8*mm - 14), yy*(yy - 1)//2 + 1):
            Qlo = -(-2*ee*ee//yy) if yy else 0
            Qhi = 2*ee*(yy - 1)
            if (mm + 3)*yy*(3 - yy) + (2*mm - 2)*ee + Qhi < 0:
                continue                                         # n_1 + x_1 >= 0 fails
            if 2*mm*ee + Qlo > (mm + 3)*yy*yy - (mm + 1)*yy - 8*mm - 14:
                continue                                         # (Pi) fails
            surv.setdefault(yy, set()).add(mm)
            break
for yy in sorted(surv):
    s = sorted(surv[yy])
    print(f"    y = {yy}: survives for {len(s)} values of m in [{s[0]}, {s[-1]}]" +
          (f" (m = {s})" if len(s) < 5 else ""))

print("(3) even m (tournament)")
psi = sp.expand(y*(y - 1)**2/2 - 3*y**2 + y)
ev = sp.expand(2*m*(y*(y - 1)/2) + y*(y - 1)**2/2 - ((m + 3)*y**2 - (m + 1)*y - 8*m - 14))
print("    LHS - RHS >= psi(y) + 8m + 14:", sp.simplify(ev - (psi + 8*m + 14)) == 0)
vals = [(t, int(psi.subs(y, t))) for t in range(0, 12)]
print("    psi(y), y = 0..11:", [v for _, v in vals])
print("    psi increasing for y >= 6:", all(sp.diff(psi, y).subs(y, t) > 0 for t in range(6, 200)),
      "; min psi =", min(v for _, v in vals), "at y =", [t for t, v in vals if v == min(w for _, w in vals)])


def min_sq(yy):
    """Exact minimum of sum(gamma^2 + beta^2) over tournaments on yy vertices (scores as equal as possible)."""
    if yy == 0:
        return 0
    E = yy*(yy - 1)//2
    qq, r = divmod(E, yy)
    sc = [qq + 1]*r + [qq]*(yy - r)
    return sum(s*s + (yy - 1 - s)**2 for s in sc)


left = [(mm, yy) for mm in range(12, 201, 2) for yy in range(0, 4*mm + 8)
        if 2*mm*(yy*(yy - 1)//2) + min_sq(yy) <= (mm + 3)*yy*yy - (mm + 1)*yy - 8*mm - 14]
print("    even m in [12,200], all y in [0,4m+7], surviving (m, y):", left)

print("(4) positive control m = 3, v = 19")
mm, vv, lam, nn = 3, 19, 12, 28
Dset = {8, 10, 12, 13, 15, 18}
T = [[1 if (j - i) % vv in Dset else 0 for j in range(vv)] for i in range(vv)]
A = [[(mm + 1 if i == j else 0) + 2*T[i][j] for j in range(vv)] for i in range(vv)]
ok = all(sum(A[i][k]*A[j][k] for k in range(vv)) == nn*(i == j) + lam for i in range(vv) for j in range(vv)) and \
     all(sum(A[k][i]*A[k][j] for k in range(vv)) == nn*(i == j) + lam for i in range(vv) for j in range(vv))
print("    A A^T = A^T A = 28I + 12J:", ok, "; row sums:", sorted({sum(r) for r in A}), "(K = 3m+7 = 16)")
print("    every row of type Y = (m+1, 2^(m+3)) = (4, 2^6):",
      all(sorted(r, reverse=True)[:7] == [4] + [2]*6 and sum(r) == 16 for r in A))
ee = sum(T[i][j] for i in range(vv) for j in range(vv))
gam = [sum(T[i][j] for i in range(vv)) for j in range(vv)]
bet = [sum(T[i][j] for j in range(vv)) for i in range(vv)]
nonadj = sum(1 for i, j in itertools.combinations(range(vv), 2) if T[i][j] == 0 and T[j][i] == 0)
print(f"    y = {vv}, x = 0, e = {ee}, non-adjacent Y pairs = {nonadj} (so not a tournament)")
idv = (mm + 3)*vv*(3 - vv) + (2*mm - 2)*ee + 2*sum(g*g for g in gam)
print("    identity: 2 n_1 = 0 =", idv)
L = 2*mm*ee + sum(g*g + c*c for g, c in zip(gam, bet))
R = (mm + 3)*vv*vv - (mm + 1)*vv - 8*mm - 14
print(f"    (Pi): LHS = {L}, RHS = {R}, holds: {L <= R}, equality: {L == R}")


def br_excludes(N):
    """Bruck-Ryser: N = 1, 2 mod 4 and N not a sum of two squares."""
    if N % 4 not in (1, 2):
        return False
    return any(pr % 4 == 3 and ex % 2 for pr, ex in sp.factorint(N).items())


print("(5) m in [12,100] with p = m^2+3m+7 prime")
for mm in range(12, 101):
    pp = mm*mm + 3*mm + 7
    if sp.isprime(pp):
        nn = (mm + 2)**2 + 3
        print(f"    m={mm:3d} n={nn:5d} p={pp:5d}  n mod 4 = {nn % 4}  BR excludes order n: {br_excludes(nn)}"
              f"  BR excludes order m: {br_excludes(mm)}  m prime power: {len(sp.factorint(mm)) == 1}")
print("    p for m = 12, 13, 14:", [(k, k*k + 3*k + 7, dict(sp.factorint(k*k + 3*k + 7))) for k in (12, 13, 14)])
