# Search code

The theorems of the paper (Theorems 1.1, 1.4, 1.6 and 1.7) are proved by hand; the finite tests in the proof of Theorem 1.7(b) are carried out by the scripts below. `rowtypes.py` and the scripts of the sections "Checks for Theorems 1.1 and 1.4", "Checks for Theorem 1.6" and "Checks for Theorem 1.7" below check the computational steps of the proofs; `enumA.c`, `isoA.py`, `stages.py`, `posctl.py`, `canon7.py` give the computer confirmation for m = 3. There the target is a 17 × 17 non-negative integer matrix A with all row and column sums 14 and A Aᵀ = AᵀA = 26 I + 10 J (Section 7 of the paper). The programs take general parameters `NN K H L`: an NN × NN matrix, every row and column with sum K and sum a(a−1) = H, distinct rows and distinct columns with inner product L. The target is `17 14 22 10`.

- `rowtypes.py`: the row types in the proof of Theorem 1.1 (direct enumeration for m <= 60; the estimate of Lemma 3.1 for 11 <= m <= 200000).
- `enumA.c`: implementation 1 (C, depth-first, doubly lexical ordering). `enumA NN K H L [maxdepth] [maxprint] [dump]` prints the number of nodes per number of rows and the solutions; with `dump` = 1 it also prints every node.
- `isoA.py`: implementation 2 (Python, breadth-first, one representative per class of partial matrices under row and column permutations). Writes the classes of each stage to `isoA_out/` and resumes from there if interrupted.
- `stages.py`: sorts the nodes of `enumA` into classes and checks, stage by stage, that they are exactly the classes of `isoA`.
- `posctl.py`: positive control. Builds the orbit matrix of a subgroup of a Singer group of PG(2, q), checks the equations, and looks it up among the solutions of `enumA`.
- `canon7.py`: brute-force canonical forms for 7 × 7 matrices; compares the solutions of `enumA` and `isoA` for PG(2, 9) and the subgroup of order 13.
- `run.sh`: all runs; outputs go to `out/`.

Checks for Theorems 1.1 and 1.4 (paper, Section 8; seconds each, `typefree_map.py` about 3 minutes):

- `typelib.py`: enumeration of row types (sum K, sum a(a-1) = H, at most v parts, product of the two largest <= lam). Used by the next three scripts.
- `check_thm.py`: the bound of Lemma 4.1 for m <= 10^6; no row type for even 0 < lam < 2m+2, m <= 40 (Theorem 1.4); the types for m = 6 and which values occur in which type (Lemma 3.3).
- `types_line.py k [mmax]`: row types on lam = 2m+2+2k; `k = 1` is the curve n = (m+2)^2 + 1 of Theorem 1.1. Requires sympy.
- `typefree_map.py M C`: for m <= M and 0 <= lam <= C*m, the lam with no row type (outside the band only odd lam).
- `vtypes2.py`: a second enumeration of row types, written separately (does not use `typelib.py`). `line m1 m2 ...` lists the types on lam = 2m+4; `band M` checks the band for m <= M and that both ends lam = 0, 2m+2 have types.
- `controls2.py`: positive controls at the ends of the band (PG(2,4)/Z3, PG(2,8)/Z7, (m+2)I + Paley for m = 2, 4, 5) and the estimate of Lemma 3.1 for 7 <= m <= 10^6.
- `enumA 13 11 14 8`: m = 2 on lam = 2m+4 (n = 17): no solution (Remark 3.5).
- `expected/`: the outputs of the runs reported in the paper.

Checks for Theorem 1.6 (n = (m+2)² + 3, λ = 2m+6, m ≥ 12; paper, Sections 5 and 8). Each script starts with a comment that says what it checks and which results are expected, including the positive controls.

- `thm16_types.py`: exact enumeration of the row types on λ = 2m+6 for 4 ≤ m ≤ 40 (Lemma 5.2), and the two analytic estimates of Lemma 5.2 for m ≤ 10⁶. The estimates cover m ≥ 14; m = 12, 13 rely on the enumeration. Positive control: other types appear for every m ≤ 11. Seconds.
- `thm16_local.py full m1 m2 …`: Lemmas 5.4–5.7 as local configurations of at most five indices, in an exact CP-SAT model of their rows and columns (all other indices counted by their pattern; no lemma of the proof is built in). Each negated conclusion must be infeasible; positive controls (a hypothesis removed) must be feasible. Run for m = 12, 15, 16, 20, 26 (both parities). `threshold m1 …`: for m = 5, 6 the negations of Lemma 5.4 are feasible, for m = 7 not. Requires ortools; about a minute per m for `full`.
- `thm16_count.py`: sympy re-derivation of the formula for 2P_w (one double count per Y index), of 2n₁, 4n₂ and of the inequality (Π) (Lemmas 5.8, 5.9); the steps of Lemma 5.11 for 12 ≤ m ≤ 401 and 0 ≤ y ≤ 2m+2; the tournament argument for even m (Remark 5.13: f(y) ≥ −30, scan for even 12 ≤ m ≤ 200); the m with p prime and the Bruck–Ryser test. Positive control: for m = 3 the matrix A = 4I + 2T (T the circulant on Z₁₉ with connection set {8, 10, 12, 13, 15, 18}) satisfies A Aᵀ = AᵀA = 28 I + 12 J, has only Y indices which do not form a tournament, and attains (Π) with equality. Seconds.
- `thm16_digraphs.c`: Lemma 5.12 (y = 5, 6, 7 Y indices, at least one X index). Enumerates the oriented graphs on y vertices (all labelled ones, or those with non-increasing out-degrees) and computes, for each, the integers m ≥ mlo satisfying the conditions (L), (N), (Π) of Lemma 5.9, which are linear in m. `thm16_digraphs y mask mlo sym` (mask: 1 = (L), 2 = (N), 4 = (Π)). Plain C99; about a minute for all runs of `run.sh`.
- `thm16_allY.py`: the case where all rows have type Y (Section 5.4, m odd, μ = (m+3)/2). Positive control m = 3 (the matrix above): every identity of Lemmas 5.14–5.16 at every vertex, and the conclusions that need μ ≥ 6 or μ ≥ 9 fail there. Clique lemma (Lemma 5.17): the closed-form criterion against numerical eigenvalues, and the exclusion of 3 ≤ t ≤ s − 2 for s ≥ 12, 9 ≤ μ ≤ 2000. Lemma 5.18: case II, the edge bound and inequality (C) for 9 ≤ μ ≤ 1000; they fail for μ = 6, 7, 8. Requires numpy, sympy. Seconds.

Checks for Theorem 1.7 (n = (m+2)² + k with odd k = 2j − 1 ≥ 5, λ = 2m+2+2j; paper, Sections 6 and 8). Each script starts with a comment that says what it checks and which results are expected, including the positive controls.

- `thm17_types.py`: exact enumeration of the row types for n = (m+2)² + k. Positive controls: Cigić's types for n = 26, and (5⁸) for k = 3, m = 11. Even k: no row at all (k ≤ 10, m ≤ 30). For j = 1, …, 12 the least m from which on the analytic estimates of Lemma 6.2 hold, and the least m from which on only X = (m+2, 2^j, 1^(2m+1)) and Y = (m+1, 2^(m+1+j)) occur; j = 3, 12 ≤ m ≤ 18 (only X and Y except (6⁸, 3) at m = 14); the estimates of Lemma 6.2 for m ≥ max(5j−1, 19), exactly in integers for j ≤ 400. Pure Python; seconds.
- `thm17_xrows.py`: rows of type X (Lemmas 6.4–6.7). The final inequality of Lemma 6.7 (sympy identity and positivity for 2 ≤ j ≤ 300); all class data satisfying Lemma 6.6 and the arrow count without the AM–HM step (they exist only for m ≤ 6); Lemmas 6.4 and 6.5 in an exact CP-SAT model of three X rows for j = 3, 4 (negations infeasible from m = 7 / 12 and 10 / 17 on, positive controls feasible); the identity Σ G(u,w) = 4m+2+2s(u) on (m+2)I + Paley tournament on F₁₁ (positive control, j = 0); parity facts; the cases of Table 1 with the Bruck–Ryser test for n and m. Requires sympy and ortools; under a minute.
- `thm17_allY.py`: all rows of type Y (Section 6.3, h = j/2). Positive controls (j, m) = (2, 3) (circulant on Z₁₉) and (8, 3) (circulant on Z₃₁, (n, m, p) = (40, 3, 37)): every identity of Lemmas 6.9 and 6.10 and the spectral bounds at every vertex, while the conclusions that need μ > 5h fail. Clique-lemma formulas (sympy, and against numerical eigenvalues). The conditions of Lemma 6.11 in exact rational arithmetic in the three ranges of Lemma 6.12 (h = 2, μ ≥ 14; h = 3, μ ≥ 18; h ≥ 4, μ ≥ 6h); the least μ₀ per h ≤ 15 (9, 14, 18, 22, …). Requires numpy, sympy; seconds.

Checks for Theorem 1.7(b) (version 6; paper, Sections 6.4, 6.5 and 8). The global argument for rows of type X lowers the bounds for 7 ≤ k ≤ 27; its last step is a finite test in exact rational arithmetic. Each script starts with a comment that says what it checks and which results are expected, including the positive controls. All four set idle priority on Windows.

- `thm17_global.py`: the test of Lemma 6.17 (no Y index) for j = 2..40 and 3j ≤ m ≤ 5j−1, and the test of Lemma 6.20 (y ≥ 1) for every admissible pair (y_P, y_Q), j = 3..15, 3j ≤ m ≤ 5j−1, s ∈ {1/20, …, 4}; prints m_X(j) of Proposition 6.21. Controls: at m_X(j) − 1 the test fails (failing pairs printed); the weighted path (2κ, 3κ, 2κ) gives a positive semidefinite Ψ + ηJ at m = 3j − 5/2. Pure Python with fractions (numpy for the control); about 2 minutes.
- `thm17_lemL.py j…`: Lemma 6.18(b) as an exact CP-SAT model of the rows of two partners and one Y index (row types and the three inner-product equations only). Negations infeasible from m = 3j − 2 on, feasible below; without a condition on the links feasible for every m (positive control). Requires ortools; under a minute for j = 3, 4, 5.
- `thm17_mtype.py j0 j1`: row types, written separately from `thm17_types.py`; for j = 3..14 the largest m ≤ 5j − 1 with a row type other than X and Y, so m_type(j) (j = 13, 14 are new). Seconds.
- `thm17_allY_sharp.py [h0 h1]`: all rows of type Y below the range of Lemma 6.12(a)–(c) (Section 6.5). For 2 ≤ h ≤ 20 the least μ₀(h) of Proposition 6.27, deciding in exact rational arithmetic (H0) μ > 3h and 1 + ε < √2, (H1) G_i bipartite (Lemma 6.10(b), or Lemmas 6.25 and 6.26 with the eigenvalue tests (2v), (3v) by principal minors), (H2) Step 1 (every configuration violates (C2_h), Lemma 6.24); prints why μ₀ − 1 fails. Controls: the closed form of the clique lemma against the exact minor test (2754 cases); Lemma 6.25 on all 126 934 labelled triangle-free graphs without induced 2P₃ on ≤ 7 vertices, on the Petersen and the Clebsch graph; (C2_h) and its identities at every vertex of the three known all-Y examples (Z₁₉, Z₃₁, Z₃³). Standard library only; about a minute.
- `thm17_general.py`: the inequalities in j and m of Section 6.6 and Lemma 6.12(e), as certificates (numerator and denominator with coefficients of one sign and non-zero constant terms; sympy, exact): row types for m ≥ max(2j+4, 34) (Lemma 6.29), no Y index for m ≥ 3j (Lemma 6.30), odd j for m ≥ 3j and even j ≥ 6 for m ≥ 4j (Proposition 6.35, with the reductions of Lemma 6.34); the σ = +1 certificates for odd j starting at 3, …, 15 are printed as expected failures, and the remaining odd j ≤ 41 are checked exactly; a control enumeration for even j ≤ 20, m = 4j−1, 4j, 4j+1; the bracket for cos(2π/7) and the range 8 ≤ h ≤ 20 000 of Lemma 6.12(e). Requires sympy; under a minute.
- `thm17_table.py`: μ₀(h) for h ≤ 7 from `thm17_allY_sharp.py`, m_X(j) from `thm17_global.py` (even j) and Proposition 6.35 (odd j); the bounds m_k of Theorem 1.7(b), the m between m_k and the computed bounds where p is composite, the m with p prime covered now but not in version 6, the largest open m with p prime; the bound of Theorem 1.7(c) against the computed one for k ≤ 201; and the first cases of Table 1 (k ≤ 39) with the Bruck–Ryser test. About 2 minutes.

Requirements: gcc; Python 3 with numpy, networkx, sympy and ortools (tested with Python 3.12.10, numpy 2.5.2, networkx 3.7, sympy 1.14.0, ortools 9.15, gcc 16.1 MinGW-w64).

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
- `thm16_types.txt`: only X and Y exactly for 12 ≤ m ≤ 40; estimates (2a), (2b) fail exactly for m ≤ 8 and m ≤ 13.
- `thm16_local_full.txt`, `thm16_local_threshold.txt`: every line `ok`, last line `all as expected: True`.
- `thm16_count.txt`: all identities `True`; in the scan of Lemma 5.11 only y = 5, 6, 7 survive (for every m), and y = 4 for m = 12 only; min psi = −30 at y = 5, even-m scan `[]`; the m = 3 control holds with equality; m with p prime 15, 16, 17, 20, 22, 26, 30, 31, 37, …
- `thm16_digraphs.txt`: with all three conditions and m ≥ 13, 0 survivors for every y = 1, …, 7 (y = 7: 71,809,639 graphs); (L)+(Π) for y = 5 and (L)+(N) for y = 6, 7: 0 survivors; controls: (L)+(N) for y = 5 has 3,290 and (L)+(Π) for y = 6 has 39,330 survivors (labelled graphs), and with m ≥ 1 there are survivors for every y = 3, …, 7.
- `thm16_allY.txt`: all assertions pass; closed form vs eigenvalues 0 mismatches; s0 = 12 at μ = 9; 0 violations; the conditions of Lemma 5.18 fail exactly for μ = 6, 7, 8 in [6, 1000].
- `thm17_types.txt`: Cigić's three types and (5⁸) in the controls; all counts 0 for even k; analytic thresholds 11, 14, 16, 17, 19, 21, 23, 26, 29, 31, 34, 37 and m_type 9, 12, 15, 15, 16, 19, 19, 24, 24, 24, 25, 27 for j = 1, …, 12; for j = 3 only X and Y for m = 12, 13, 15–18; every check `True`.
- `thm17_xrows.txt`: identity and positivity `True`; consistent class data only for j = 1: [4], j = 3: [2], j = 5: [2, 4], j = 7: [2, 3, 4, 6], j = 2: [1, 2, 3], j = 4: [1, …, 5]; Paley control `True`; first cases with neither order excluded by Bruck–Ryser under the bounds of Theorem 1.7(a) (905, 28, 877), (4361, 64, 4297) for k = 5, (683, 24, 659), (848, 27, 821) for k = 7, (685, 24, 661) for k = 9; local models infeasible from m = 7 (a, b) and 12 (c) for j = 3, from 10 and 17 for j = 4, controls feasible.
- `thm17_allY.txt`: all identities `True` for both controls (no contradiction there: G_i not bipartite, μ ≤ 5h); 0 mismatches; the three ranges `True`; μ₀ = 9, 14, 18, 22, 26, 31, … for h = 1, 2, 3, …; minimum coefficients 32 and 16; p = 429 = 3·11·13 and 515 = 5·103 for k = 7, m = 19, 21.
- `thm17_global.txt`: (A) closes for every 3j ≤ m ≤ 5j−1 and fails at m = 3j−1 for all j = 2..40; m_X = 10, 16, 18, 24, 24, 32, 29, 40, 35, 47, 41, 55, 46 for j = 3..15, with failing pairs at m_X − 1; (C) eigenvalues 0 and two positive ones.
- `thm17_lemL.txt`: UU and LL `OPT` (feasible) for m ≤ 3j−3 and `INF` for 3j−2 ≤ m ≤ 3j+1; `none` feasible throughout (j = 3, 4, 5).
- `thm17_mtype.txt`: m_type = 15, 15, 16, 19, 19, 24, 24, 24, 25, 27, 29, 31 for j = 3..14.
- `thm17_allY_sharp.txt`: controls 0 mismatches, 0 violations (44 545 equalities), Petersen α = 4 ≥ 3, Clebsch α = 5 = 5, the three examples `True` with a triangle in every G_i; μ₀ = 13, 16, 21, 26, 30, 34, 37, 41, 44, 48, 51, 55, 58, 62, 65, 69, 72, 76, 79 for h = 2..20 (odd m ≥ 21, 25, 33, …, 117); at μ₀ − 1 a surviving Step 1 configuration for h = 2 and B(|R|) < n₁ for h ≥ 3.
- `thm17_general.txt`: every certificate `OK` except the seven expected control failures; exact tests `True`; `all as expected: True`.
- `thm17_table.txt`: μ₀ = 13, 16, 21, 26, 30, 34 (h = 2..7); m_X = 9, 16, 15, 24, 21, 32, 27, 40, 33, 47, 39, 55 for j = 3..14; m_k = 12, 16, 16, 24, 13, 31, 24, 37, 30, 47, 37, 55 for k = 5..27; the bound of (c) valid for every k ≤ 201; first cases with content (407, 18, 389) for k = 7, (333, 16, 317) for k = 9, (795, 26, 769) for k = 11, (2424, 47, 2377) for k = 23, …

Source licence: MIT (`LICENSE` in this directory).
