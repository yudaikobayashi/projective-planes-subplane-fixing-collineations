"""brute-force canonical forms (max over row permutations of the column-sorted matrix) for small
matrices: compares enumA's doubly-lexical solutions with isoA's classes and the real orbit matrix."""
import itertools, sys
def canon(M):
    best = None
    for p in itertools.permutations(range(len(M))):
        R = [M[i] for i in p]
        cols = sorted(zip(*R), reverse=True)
        C = tuple(zip(*cols))
        if best is None or C > best: best = C
    return best
def read_enum(fn, m):
    sols, cur = [], None
    for line in open(fn):
        line = line.strip()
        if line.startswith("SOLUTION"): cur = []; sols.append(cur)
        elif cur is not None and line and line[0].isdigit():
            cur.append([int(c) for c in line])
            if len(cur) == m: cur = None
    return sols
m = int(sys.argv[1])
E = {canon(M) for M in read_enum(sys.argv[2], m)}
I = set()
for line in open(sys.argv[3]):
    w = line.split()
    if len(w) == m and all(len(x) == m and x.isdigit() for x in w):
        I.add(canon([[int(c) for c in x] for x in w]))
print("enumA classes", len(E), "isoA classes", len(I), "equal", E == I)
# real orbit matrix PG(2,9)/Z13 from difference set
D = [0, 1, 3, 9, 27, 49, 56, 61, 77, 81]
A = [[0]*7 for _ in range(7)]
for i in range(7):
    for d in D: A[i][(d+i) % 7] += 1
print("real matrix class in isoA list:", canon(A) in I)
