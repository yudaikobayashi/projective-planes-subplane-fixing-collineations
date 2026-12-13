"""posctl.py -- positive control: orbit matrices of real planes PG(2,q) under a subgroup
of a Singer group must appear in enumA's output (which lists every doubly-lexically
ordered solution).
Usage: python posctl.py q p enumA_output_file
 builds a planar difference set mod q^2+q+1 (backtracking), takes the subgroup of order p
 (translations by v/p), computes the (v/p) x (v/p) orbit matrix, checks the equations,
 brings it to a doubly lexical ordering and looks for it among the SOLUTION blocks."""
import sys

q, p, fn = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
v = q * q + q + 1
assert v % p == 0
m = v // p


def diffset():
    D = [0, 1]
    used = {1, v - 1}
    def rec():
        if len(D) == q + 1:
            return True
        for x in range(D[-1] + 1, v):
            new = set()
            ok = True
            for d in D:
                for e in ((x - d) % v, (d - x) % v):
                    if e in used or e in new:
                        ok = False; break
                    new.add(e)
                if not ok: break
            if ok:
                D.append(x); used.update(new)
                if rec(): return True
                D.pop(); used.difference_update(new)
        return False
    assert rec()
    return D


def singer():
    """q prime: Singer difference set via GF(q^3) = GF(q)[x]/(f), f = x^3 - a x - b primitive;
    D = {i : coefficient of x^2 in x^i is 0}, i mod v."""
    assert all(q % r for r in range(2, q))
    def mul(u, w, a, b):
        c = [0] * 5
        for i in range(3):
            for j in range(3):
                c[i + j] += u[i] * w[j]
        for d in (4, 3):  # x^3 = a x + b
            t = c[d]; c[d] = 0
            c[d - 2] += a * t; c[d - 3] += b * t
        return [z % q for z in c[:3]]
    N = q ** 3 - 1
    for a in range(q):
        for b in range(1, q):
            e = [1, 0, 0]; x = [0, 1, 0]; order = None
            for i in range(1, N + 1):
                e = mul(e, x, a, b)
                if e == [1, 0, 0]:
                    order = i; break
            if order == N:
                D = []; e = [1, 0, 0]
                for i in range(v):
                    if e[2] == 0: D.append(i)
                    e = mul(e, x, a, b)
                return D
    raise SystemExit("no primitive")


D = singer() if len(sys.argv) > 4 and sys.argv[4] == "singer" else diffset()
# orbits of <x -> x + m> (order p): classes mod m
A = [[0] * m for _ in range(m)]
for i in range(m):
    for d in D:
        A[i][(d + i) % m] += 1
n = q
for i in range(m):
    assert sum(A[i]) == n + 1
    for k in range(m):
        ip = sum(A[i][j] * A[k][j] for j in range(m))
        assert ip == (n + p if i == k else p), (i, k, ip)
        ipc = sum(A[j][i] * A[j][k] for j in range(m))
        assert ipc == (n + p if i == k else p)
print("difference set", D, "orbit matrix OK: A A^T = A^T A = %dI + %dJ" % (n, p))

# doubly lexical ordering by alternating sorts (terminates: each nontrivial sort
# strictly increases the matrix read row-major in lex order... we just iterate and assert stability)
B = [row[:] for row in A]
for it in range(1000):
    B.sort(reverse=True)
    cols = sorted(zip(*B), reverse=True)
    C = [list(r) for r in zip(*cols)]
    if C == B and sorted(C, reverse=True) == C:
        break
    B = C
else:
    raise SystemExit("no convergence")
key = ["".join(map(str, r)) for r in B]

sols, cur = [], None
for line in open(fn):
    line = line.strip()
    if line.startswith("SOLUTION"):
        cur = []; sols.append(cur)
    elif cur is not None and line and line[0].isdigit() and not line.startswith("level"):
        cur.append(line)
        if len(cur) == m: cur = None
print("enumA solutions read:", len(sols))
print("real orbit matrix found among them:", key in sols)
