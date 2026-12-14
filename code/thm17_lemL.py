"""thm17_lemL.py -- Lemma 6.18(b) (a Y index is linked to exactly one of two partners) as a local statement
(Theorem 1.7(b), paper Section 6.4; Remark 6.22).

Setting: k = 2j - 1, v = 4m+3+2j, lam = 2m+2+2j, M = m+1+j.  An exact CP-SAT model of three full rows of B:
two X rows u, w (entries 2 in j columns, 1 in 2m+1 columns, 0 on the diagonal) with G(u,w) = 2, and one Y row r
(entries 2 in M columns, no entry 1, 0 on the diagonal).  The only constraints are the row types and the three
inner-product equations D_a B_{ba} + D_b B_{ab} + <B_a, B_b> = lam (D = m+2 for X, m+1 for Y); no lemma is built
in.  "Linked" means an arrow between r and the X index (B_{ur} = 2 or B_{ru} = 2).
Cases:  UU: r linked to neither u nor w (negation of the lemma; the proof gives m <= 3j-3);
        LL: r linked to both (negation; the proof gives m <= 3j-2);
        none: no condition on the links (positive control).
Expected, for j = 3, 4, 5 and 3j-4 <= m <= 3j+1:
  UU feasible for m <= 3j-3 and infeasible for m >= 3j-2; LL infeasible for m >= 3j-2 (feasible at 3j-3);
  none feasible for every m.  So the bound m >= 3j-1 of the proof is attained by the local model up to one.
Usage: python thm17_lemL.py 3 4 5        (requires ortools; 2 workers; a few minutes)
"""
import sys
try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # idle priority
except Exception:
    pass
from ortools.sat.python import cp_model


def solve(j, m, case, tl=120):
    v = 4 * m + 3 + 2 * j
    lam = 2 * m + 2 + 2 * j
    M = m + 1 + j
    mdl = cp_model.CpModel()
    U, W, R = 0, 1, 2

    def xrow(own):
        oh = [[mdl.NewBoolVar('') for _ in range(3)] for _ in range(v)]   # one-hot value 0, 1, 2
        for c in range(v):
            mdl.AddExactlyOne(oh[c])
        mdl.Add(oh[own][0] == 1)
        mdl.Add(oh[R][1] == 0)                     # no entry 1 in a Y column
        mdl.Add(sum(oh[c][2] for c in range(v)) == j)
        mdl.Add(sum(oh[c][1] for c in range(v)) == 2 * m + 1)
        return oh

    def yrow(own):
        oh = [[mdl.NewBoolVar('') for _ in range(3)] for _ in range(v)]
        for c in range(v):
            mdl.AddExactlyOne(oh[c])
            mdl.Add(oh[c][1] == 0)
        mdl.Add(oh[own][0] == 1)
        mdl.Add(sum(oh[c][2] for c in range(v)) == M)
        return oh

    bu, bw, br = xrow(U), xrow(W), yrow(R)
    val = lambda oh, c: oh[c][1] + 2 * oh[c][2]

    def ip(a, b):
        terms = []
        for c in range(v):
            for p in (1, 2):
                for q in (1, 2):
                    z = mdl.NewBoolVar('')
                    mdl.AddBoolAnd([a[c][p], b[c][q]]).OnlyEnforceIf(z)
                    mdl.AddBoolOr([a[c][p].Not(), b[c][q].Not()]).OnlyEnforceIf(z.Not())
                    terms.append(p * q * z)
        return sum(terms)

    D = {U: m + 2, W: m + 2, R: m + 1}
    rows = {U: bu, W: bw, R: br}
    for a, b in ((U, W), (U, R), (W, R)):
        mdl.Add(D[a] * val(rows[b], a) + D[b] * val(rows[a], b) + ip(rows[a], rows[b]) == lam)
    mdl.Add(val(bu, W) + val(bw, U) == 2)          # u, w partners
    lu = val(bu, R) + val(br, U)
    lw = val(bw, R) + val(br, W)
    if case == 'UU':
        mdl.Add(lu == 0)
        mdl.Add(lw == 0)
    elif case == 'LL':
        mdl.Add(lu >= 2)
        mdl.Add(lw >= 2)
    # symmetry: the columns other than u, w, r in non-increasing lexicographic order of (B_u, B_w, B_r)
    keys = [9 * val(bu, c) + 3 * val(bw, c) + val(br, c) for c in range(v)]
    for c in range(3, v - 1):
        mdl.Add(keys[c] >= keys[c + 1])
    s = cp_model.CpSolver()
    s.parameters.num_workers = 2
    s.parameters.max_time_in_seconds = tl
    return s.StatusName(s.Solve(mdl))


if __name__ == "__main__":
    for j in map(int, sys.argv[1:] or ['3', '4', '5']):
        for case in ('UU', 'LL', 'none'):
            out = [f"{m}:{solve(j, m, case)[:3]}" for m in range(3 * j - 4, 3 * j + 2)]
            print(f"j={j} {case:4s}: " + ' '.join(out), flush=True)
