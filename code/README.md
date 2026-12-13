# Search code

The theorems of the paper (Theorem 1.1 and Theorem 1.4) are proved by hand. `rowtypes.py` and the scripts of the section "Checks for Theorems 1.1 and 1.4" below check the computational steps of the proofs; `enumA.c`, `isoA.py`, `stages.py`, `posctl.py`, `canon7.py` give the computer confirmation for m = 3. There the target is a 17 × 17 non-negative integer matrix A with all row and column sums 14 and A Aᵀ = AᵀA = 26 I + 10 J (Section 4 of the paper). The programs take general parameters `NN K H L`: an NN × NN matrix, every row and column with sum K and sum a(a−1) = H, distinct rows and distinct columns with inner product L. The target is `17 14 22 10`.

- `rowtypes.py`: the row types in the proof of Theorem 1.1 (direct enumeration for m <= 60; the estimate of Lemma 3.1 for 11 <= m <= 200000).
- `enumA.c`: implementation 1 (C, depth-first, doubly lexical ordering). `enumA NN K H L [maxdepth] [maxprint] [dump]` prints the number of nodes per number of rows and the solutions; with `dump` = 1 it also prints every node.
- `isoA.py`: implementation 2 (Python, breadth-first, one representative per class of partial matrices under row and column permutations). Writes the classes of each stage to `isoA_out/` and resumes from there if interrupted.
- `stages.py`: sorts the nodes of `enumA` into classes and checks, stage by stage, that they are exactly the classes of `isoA`.
- `posctl.py`: positive control. Builds the orbit matrix of a subgroup of a Singer group of PG(2, q), checks the equations, and looks it up among the solutions of `enumA`.
- `canon7.py`: brute-force canonical forms for 7 × 7 matrices; compares the solutions of `enumA` and `isoA` for PG(2, 9) and the subgroup of order 13.
- `run.sh`: all runs; outputs go to `out/`.

Checks for Theorems 1.1 and 1.4 (paper, Section 6; seconds each, `typefree_map.py` about 3 minutes):

- `typelib.py`: enumeration of row types (sum K, sum a(a-1) = H, at most v parts, product of the two largest <= lam). Used by the next three scripts.
- `check_thm.py`: the bound of Lemma 4.1 for m <= 10^6; no row type for even 0 < lam < 2m+2, m <= 40 (Theorem 1.4); the types for m = 6 and which values occur in which type (Lemma 3.3).
- `types_line.py k [mmax]`: row types on lam = 2m+2+2k; `k = 1` is the curve n = (m+2)^2 + 1 of Theorem 1.1. Requires sympy.
- `typefree_map.py M C`: for m <= M and 0 <= lam <= C*m, the lam with no row type (outside the band only odd lam).
- `vtypes2.py`: a second enumeration of row types, written separately (does not use `typelib.py`). `line m1 m2 ...` lists the types on lam = 2m+4; `band M` checks the band for m <= M and that both ends lam = 0, 2m+2 have types.
- `controls2.py`: positive controls at the ends of the band (PG(2,4)/Z3, PG(2,8)/Z7, (m+2)I + Paley for m = 2, 4, 5) and the estimate of Lemma 3.1 for 7 <= m <= 10^6.
- `enumA 13 11 14 8`: m = 2 on lam = 2m+4 (n = 17): no solution (Remark 3.5).
- `expected/`: the outputs of the runs reported in the paper.

Requirements: gcc; Python 3 with numpy, networkx and sympy (tested with Python 3.12.10, numpy 2.5.2, networkx 3.7, sympy 1.14.0, gcc 16.1 MinGW-w64).

    bash run.sh

Expected results (`expected/`):

- `rowtypes.txt`: rows of type Z exist only for m = 3, 4, 6, 7, 8.

- `enumA_17_14_22_10.txt`: 26,350 nodes, 37 with 13 rows, none with 14; `solutions 0`.
- `isoA_17_14_22_10.log`: 3, 27, 270, 1184, 1412, 415, 129, 73, 32, 18, 9, 4, 1, 0 classes with 1, …, 14 rows; `no completion: no matrix exists`.
- `stages.txt`: `all stages agree: True` (about 1.5 hours on a shared machine).
- `posctl.txt`: the real orbit matrix is found in all four controls; 5 classes for PG(2, 9) / Z13 in both programs.
- `enum_m1_9_8_8_6.txt`: for m = 1 the matrix exists (2 solutions in doubly lexical order).
- `check_thm.txt`: `(1a)` and `(1b)` empty lists; for m = 6 the types `{8,2,1^13}`, `{7,2^8}`, `{4^4,3,2^2}`, with 3 and 4 only in the third.
- `types_line_1.txt`, `vtypes2_line.txt`: on lam = 2m+4, types other than X, Y only for m = 3, 4, 6, 7, 8 (the two enumerations agree).
- `vtypes2_band.txt`: no type in the band for m <= 60; types at both ends for every m <= 60.
- `typefree_map.txt`: for m <= 19 the band is free of types, and outside it only odd lam are.
- `controls2.txt`: all five control matrices satisfy A Aᵀ = AᵀA = nI + lam J; the estimate fails only for m = 7, 8, 9, 10.
- `enumA_13_11_14_8.txt`: `solutions 0`.

Source licence: MIT (`LICENSE` in this directory).
