# Projective planes with no collineation of prime order n − m fixing a subplane of order m (orders (m+2)² + 1, including order 23 in a plane of order 26, all orders strictly between (m+1)² and (m+2)² − 1, orders (m+2)² + 3 for all m ≥ 12, and orders (m+2)² + k for every odd k ≥ 5 and m ≥ max(15, (5k+3)/2), with bounds about 3k/2 for k ≡ 1 mod 4 and for even m, and 3k/2 for odd m when 63 ≤ k ≤ 159; Lean 4 formalization)

**Main theorem (Theorem 1.1).** Let m ≥ 3, n = (m+2)² + 1, and suppose that p = n − m is prime. Then a projective plane of order n has no collineation of order p that fixes a subplane of order m pointwise.

**Theorem 1.4 (no row types).** Let m ≥ 2 and (m+1)² < n < (m+2)² − 1, and suppose that p = n − m is prime. Then a projective plane of order n has no collineation of order p that fixes a subplane of order m pointwise; not even a single row of the orbit matrix exists. The range cannot be widened.

**Theorem 1.6 (n = (m+2)² + 3).** Let m ≥ 12, n = (m+2)² + 3, and suppose that p = n − m = m² + 3m + 7 is prime. Then a projective plane of order n has no collineation of order p that fixes a subplane of order m pointwise.

**Theorem 1.7 (n = (m+2)² + k, k odd ≥ 5).** Let k ≥ 5 be odd, n = (m+2)² + k, and suppose that p = n − m = m² + 3m + 4 + k is prime. If (a) m ≥ max(15, (5k+3)/2), or (b) k ≤ 27 and m ≥ m_k, where

| k | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 | 27 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| m_k | 12 | 16 | 16 | 24 | 13 | 30 | 24 | 19 | 30 | 42 | 37 | 50 |
| (a) | 15 | 19 | 24 | 29 | 34 | 39 | 44 | 49 | 54 | 59 | 64 | 69 |

or (c) k ≡ 1 (mod 4), k ≥ 13 and m ≥ 3(k+1)/2; or k ≡ 3 (mod 4), k ≥ 7, m even and m ≥ 3(k+1)/2 (m ≥ 16 for k = 7, m ≥ 20 for k = 11); or k ≡ 3 (mod 4), m odd, and either k ≤ 159 and m ≥ max(3(k+1)/2, m_Y(k)), or k ≥ 19 and m ≥ max(2k+3, 81(k+1)/40 − 4), where m_Y(k) = 2μ₀(h) − 1 − 2h, h = (k+1)/4, with μ₀ from Proposition 6.27 of the paper; for 63 ≤ k ≤ 159 the odd case is just m ≥ 3(k+1)/2, and for k ≤ 59

| k | 7 | 11 | 15 | 19 | 23 | 27 | 31 | 35 | 39 | 43 | 47 | 51 | 55 | 59 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| m_Y(k) | 21 | 25 | 33 | 41 | 47 | 53 | 57 | 63 | 67 | 73 | 77 | 83 | 87 | 93 |


then a projective plane of order n has no collineation of order p that fixes a subplane of order m pointwise. For k = 5 (a) holds for all m ≥ 12, since p is composite for m = 12, 13, 14; for even k, p is even. Part (a) is the bound of version 5 and is formalized in Lean; part (b) is from version 6, with lower values for k = 9, 13, 21, 23, 25, 27 in version 7 and for k = 15, 19, 23, 27 in version 8; part (c) is new in version 7, and version 8 extends it for k ≡ 3 (mod 4) (even m from 3(k+1)/2 on, and odd m for k ≤ 159).

In words: if n − 1 is the square of m + 2, then a projective plane of order n has no collineation of prime order n − m that fixes a subplane of order m pointwise. The cases with content (a plane of order m exists or is not excluded) begin with (n, m, p) = (26, 3, 23), (122, 9, 113), (401, 18, 383), (677, 24, 653); other cases such as (65, 6, 59) and (530, 21, 509) hold trivially, since Bruck–Ryser excludes a plane of order m (the statement about the orbit matrix still holds). The same holds whenever n lies strictly between (m+1)² and (m+2)² − 1, for example (n, m, p) = (20, 3, 17), (68, 7, 61), (91, 8, 83) (the case (20, 3, 17) was already settled by Cigić in 1985, without any assumption on fixed points). One step further, n = (m+2)² + 3, the same holds for all m ≥ 12; the first cases are (n, m, p) = (292, 15, 277), (327, 16, 311), (364, 17, 347), where Bruck–Ryser does not exclude a plane of order n, and planes of order 16 and 17 exist (a plane of order 15 is open). The same holds on every curve n = (m+2)² + k with odd k ≥ 5 once m ≥ max(15, (5k+3)/2) (for k = 5 all m ≥ 12), for 7 ≤ k ≤ 27 already from the lower bounds m_k of Theorem 1.7(b) (for example m ≥ 16, 16, 24, 13 for k = 7, 9, 11, 13), and for larger k from m ≥ 3(k+1)/2 (Theorem 1.7(c); for k ≡ 3 (mod 4) and odd m with k ≤ 59 from the bound m_Y(k)); the first cases in which Bruck–Ryser excludes neither a plane of order n nor one of order m are (n, m, p) = (905, 28, 877) and (4361, 64, 4297) for k = 5, (407, 18, 389) and (683, 24, 659) for k = 7, (333, 16, 317) and (370, 17, 353) for k = 9, (795, 26, 769) for k = 11, (799, 26, 773) for k = 15, (1463, 36, 1427) for k = 19, (1787, 40, 1747) for k = 23, and (2143, 44, 2099) for k = 27. The first case answers a question of Cigić (1986): a projective plane of order 26 has no collineation of order 23 (Corollary 1.2), so the collineation group of a projective plane of order 26 is a {3, 5, 13}-group, as Cigić conjectured (Corollary 1.3; the Cigić conjecture is treated in [projective-plane-order-26-cigic-conjecture](https://github.com/yudaikobayashi/projective-plane-order-26-cigic-conjecture)).

Why it matters: the existence of a projective plane of order 26 is open, and only partial information on its collineations was known; this result settles the case of order 23 left open since 1986, and it does so for infinite families of orders with short proofs by hand. Theorems 1.1, 1.4, 1.6 and 1.7 are formalized in Lean 4 (no sorry, no native_decide, standard axioms only).

> **Status.** **Not peer reviewed.** Version 8 (December 2026). All four theorems have proofs by hand (in the paper), re-derived and checked separately; the computational steps of the proofs are checked by scripts in [`code/`](code/).
> Version 1 assumed m odd; version 2 removes this assumption (new cases m ≡ 0 mod 6) and adds Theorem 1.4. Version 3 adds Theorem 1.6 for even m. Version 4 proves Theorem 1.6 for all m ≥ 12 (new: odd m, first case (292, 15, 277)); its two new parts were each re-derived and checked in a separate, independent verification. Version 5 adds Theorem 1.7 (all odd k ≥ 5); its two parts, k ≡ 1 and k ≡ 3 (mod 4), were each re-derived and checked in a separate, independent verification. Version 6 adds Theorem 1.7(b): lower bounds for 7 ≤ k ≤ 27, from a global argument for the rows of type X (paper, Section 6.4); the argument was re-derived and checked in a separate, independent verification, which recomputed every bound with separately written scripts and found the same values. Version 7 adds Theorem 1.7(c) (bounds for all k) and lowers the bounds of (b) for k = 9, 13, 21, 23, 25, 27 to 16, 13, 30, 47, 37, 55 (paper, Sections 6.5, 6.6 and 6.8, and Lemma 6.12(e)); the new lemmas were re-derived and checked in separate, independent verifications, which rebuilt the polynomial certificates with different parametrisations; the scripts `thm17_allY_sharp.py`, `thm17_general.py` and `thm17_table.py` check every computational step. Version 8 treats the rows of type X for k ≡ 3 (mod 4) down to m ≥ 3(k+1)/2 (paper, Section 6.7: an exact count of the Y indices, which for even m makes them a tournament, and a sharper penalty in the test), extends the computation of μ₀(h) for the case "all rows of type Y" to h ≤ 40, and so extends Theorem 1.7(c) to k ≡ 3 (mod 4), k ≥ 7, for even m ≥ 3(k+1)/2 and (with explicit bounds for k ≤ 59) for odd m, and lowers the bounds of (b) for k = 15, 19, 23, 27 to 30, 19, 42, 50; the new section was re-derived and checked in a separate, independent verification, which rebuilt the polynomial certificates with a different parametrisation; the new scripts `thm17_evenj_cert.py` and `thm17_evenj_exact.py` check its certificates and finite steps.
> For m = 3 (n = 26, p = 23) Theorem 1.1 was also confirmed by an exhaustive computer search with two separately written programs that agree at every stage, and by a Lean 4 formalization of the proof that uses only the standard axioms. Lean covers all of Theorem 1.1 (every m ≥ 3: `Plane26.Family.no_collineation` in `lean/Plane26/Family.lean`) and all of Theorem 1.4, from a collineation of a projective plane to the contradiction (`Plane26.BandPlane.no_collineation` in `lean/Plane26/BandPlane.lean`, with the orbit-matrix lemma for every m as `orbit_matrix`); both use only the standard axioms. Theorem 1.6 is formalized for every m ≥ 12 (`Plane26.Three.no_collineation` in `lean/Plane26/ThreeAllY.lean`; the spectral steps are replaced by explicit test vectors). Theorem 1.7(a), the bound of version 5, is formalized (`Plane26.Family7.no_collineation` in `lean/Plane26/Family7AllY.lean`), and so is Theorem 1.7(c) for k ≡ 1 (mod 4) (`Plane26.Family7.no_collineation_c1` in `lean/Plane26/Family7Odd.lean`); part (b) and the case k ≡ 3 (mod 4) of part (c) are not formalized.
> *Literature search.* We did not find any of the four theorems, or a proof of Cigić's conjecture, in the literature we searched. The set-up is known: the row equations of the orbit matrix (row sum, sum of squares, bound on inner products) are in Roth (1964, §3), who builds on the tactical decompositions of Dembowski (1958); for p = n − m his inequality (9) gives only n ≥ (m+1)².
> Most derivations, programs and the formalization were made by AI (Claude, Anthropic) under the author's direction. The result does not decide whether a projective plane of order 26 exists.

## Terms

- A **projective plane of order n** has n² + n + 1 points and as many lines; every line has n + 1 points, every point is on n + 1 lines, two points span one line and two lines meet in one point. A **subplane** of order m is a set of points and lines that is itself a projective plane of order m.
- A **collineation** is a permutation of the points that maps lines to lines.
- The **orbit matrix** of a collineation σ of prime order records, for each σ-orbit of lines and each σ-orbit of points, how many points of the orbit lie on a line of the orbit. Here (Lemma 2.2 of the paper) the part for the orbits without fixed points is a (4m+5) × (4m+5) non-negative integer matrix A with row and column sums 3m+5 and A Aᵀ = AᵀA = n I + (2m+4) J. Theorem 1.1 shows that A does not exist. In general A is v × v with v = n − m², row and column sums n − m² − m, and A Aᵀ = AᵀA = n I + λ J with λ = n − (m+1)²; Theorem 1.4 is the range 0 < λ < 2m + 2.

## Results

Numbers as in the paper ([`paper/main.pdf`](paper/main.pdf)).

- **Theorem 1.1.** Let m ≥ 3, n = (m+2)² + 1, and p = n − m prime. A projective plane of order n has no collineation of order p fixing a subplane of order m pointwise. Primality of p forces 3 | m. Cases (m, n, p) = (3, 26, 23), (6, 65, 59), (9, 122, 113), (18, 401, 383), (21, 530, 509), (24, 677, 653), (33, 1226, 1193), …; in each, n is not excluded by Bruck–Ryser. For m = 6, 21, 33, 54, 69, … Bruck–Ryser excludes a plane of order m, so those cases hold trivially (the statement on the orbit matrix still holds); a plane of order m exists for m = 3, 9 and is open for m = 18, 24, 36.
- **Corollary 1.2.** A projective plane of order 26 has no collineation of order 23. (By Cigić, such a collineation fixes a subplane of order 3.)
- **Corollary 1.3.** The collineation group of a projective plane of order 26 is a {3, 5, 13}-group (Cigić's conjecture).
- **Theorem 1.4.** Let m ≥ 2, (m+1)² < n < (m+2)² − 1, and p = n − m prime. A projective plane of order n has no collineation of order p fixing a subplane of order m pointwise: no row of the orbit matrix exists.
- **Corollary 1.5.** If n ≥ 10 is neither a square nor one less than a square, m = ⌊√n⌋ − 1 and n − m is prime, then a projective plane of order n has no collineation of order n − m fixing a subplane of order m pointwise.
- **Theorem 1.6.** Let m ≥ 12, n = (m+2)² + 3, and p = n − m = m² + 3m + 7 prime. A projective plane of order n has no collineation of order p fixing a subplane of order m pointwise. p is not prime for m = 12, 13, 14; the cases begin (m, n, p) = (15, 292, 277), (16, 327, 311), (17, 364, 347), (20, 487, 467), (22, 579, 557), (26, 787, 761), (30, 1027, 997), (31, 1092, 1061), (37, 1524, 1487), (41, 1852, 1811), (47, 2404, 2357), (50, 2707, 2657), …; n ≡ 0 mod 4 (m odd) or 3 mod 4 (m even), so Bruck–Ryser never applies to n. A plane of order m exists for m = 16, 17, 31, 37, 41, 47, 61, 71 (prime powers), is excluded by Bruck–Ryser for m = 22, 30, 66 (those cases hold trivially), and is open for m = 15, 20, 26, 50, 72, 75, 76; all cases except the Bruck–Ryser ones have content. The orbit matrix (v = 4m+7, λ = 2m+6) does not exist for any m ≥ 12 except possibly m = 13 (Proposition 5.1), where only the case "all rows of type Y" is open; for m = 3 such a matrix exists.
- **Theorem 1.7.** Let k ≥ 5 be odd, n = (m+2)² + k, and p = n − m = m² + 3m + 4 + k prime, and (a) m ≥ max(15, (5k+3)/2), or (b) k ≤ 27 and m ≥ m_k (table above), or (c) k ≡ 1 (mod 4), k ≥ 13, m ≥ 3(k+1)/2, or k ≡ 3 (mod 4), k ≥ 7, m even, m ≥ 3(k+1)/2 (16, 20 for k = 7, 11), or k ≡ 3 (mod 4), m odd, and k ≤ 159, m ≥ max(3(k+1)/2, m_Y(k)), or k ≥ 19, m ≥ max(2k+3, 81(k+1)/40 − 4). A projective plane of order n has no collineation of order p fixing a subplane of order m pointwise. Bounds of (a): m ≥ 15 for k = 5 (and, as p is composite for m = 12, 13, 14, all m ≥ 12), m ≥ 19, 24, 29, 34, 39 for k = 7, 9, 11, 13, 15; (b) lowers them to m ≥ 16, 16, 24, 13, 30, and up to k = 27; (c) gives m ≥ 45, 51, 57 for k = 29, 33, 37 and, for k = 31, 35, 39, even m ≥ 48, 54, 60 and odd m ≥ 57, 63, 67 (Table 1 of the paper). With (b), the first cases with content become (407, 18, 389) for k = 7 (order 18 open), (333, 16, 317) for k = 9 (order 16 exists), (795, 26, 769) for k = 11, (799, 26, 773) for k = 15 (an even m below m_15, from (c)), (1463, 36, 1427) for k = 19, (1787, 40, 1747) for k = 23, (2143, 44, 2099) and (3052, 53, 2999) for k = 27; the cases m = 21 for k = 13 (p = 521) and m = 47 for k = 23 (p = 2377), open in version 6, are settled. For k ≡ 1 (mod 4), n ≡ 1, 2 (mod 4) and Bruck–Ryser often excludes a plane of order n: for k = 5 the cases m = 16, 17, 23, 25 are trivial, and the first cases with content (neither order excluded) are (n, m, p) = (905, 28, 877) (order 28 open) and (4361, 64, 4297) (order 64 exists); (5189, 70, 5119) is trivial since a plane of order 70 is excluded. For k ≡ 3 (mod 4), n ≡ 0, 3 (mod 4) and Bruck–Ryser never excludes n: under the bounds of (a), for k = 7 the first cases are (683, 24, 659) (683 is prime; order 24 open) and (848, 27, 821) (order 27 exists); for k = 9 they are (685, 24, 661) and (850, 27, 823); for k = 11, 13, 15 they begin (1100, 31, 1069), (8477, 90, 8387), (1696, 39, 1657). The orbit matrix (v = 4m+3+2j, λ = 2m+2+2j, k = 2j − 1) does not exist for the m of (a) except possibly k = 7, m = 19 (only "all rows of type Y" open; p = 429 composite) (Propositions 6.1 and 6.27); for (b) the exceptions are listed in Proposition 6.40 and the proof of (b); for (c) there are none. Still open with p prime for k ≡ 3 (mod 4) and m ≥ 3(k+1)/2 (all odd m, only "all rows of type Y" open, except (k, m) = (11, 19), where rows of type X are not excluded either): m = 15 (k = 7), 19, 23 (k = 11), 25, 27, 29 (k = 15), 41 (k = 23), 47, 49 (k = 27), 51 (k = 31), 55, 59, 61 (k = 35), 61, 63, 65 (k = 39), and none for 43 ≤ k ≤ 159; below 3(k+1)/2, for example m = 18 for k = 19 (p = 401). A lower bound on m is needed even with p prime: for (n, m, p) = (40, 3, 37) (k = 15) an orbit matrix exists (circulant on Z₃₁).

*Proof idea.* Theorem 1.1: the row and column sums and A Aᵀ = n I + (2m+4) J leave the row types X = (m+2, 2, 1^(2m+1)), Y = (m+1, 2^(m+2)) and, only for m = 3 and m = 6 (among m with p prime), one more type, which a short counting argument excludes. Two rows of type Y would need a common column with entry 2, which the entries 2 of the X columns do not allow, so there is at most one; a complement property of type X (which holds exactly on the curve n = (m+2)² + 1) then gives a contradiction. Theorem 1.4: for 0 < λ < 2m + 2, a convexity estimate shows that no single row can satisfy the row conditions. Theorem 1.6: for m ≥ 12 the row types are X = (m+2, 2², 1^(2m+1)) and Y = (m+1, 2^(m+3)) (m = 12, 13 by enumeration). Local lemmas about at most five indices show that the entries 2 between X indices contain no path of length two. If there is an X row, a double count for each Y index turns this into three conditions on the oriented graph of the entries 2 between the y Y indices; together with y ≤ 2m + 2 they leave only y = 5, 6, 7, which a case analysis by hand excludes for m ≥ 13 (also checked by enumerating all oriented graphs on 5, 6, 7 vertices), without using the parity of m. If all rows have type Y, m is odd and A = (m+1)I + 2T with T an oriented graph whose eigenvalues lie on a circle; interlacing bounds the second eigenvalue of the underlying graph by 1 + ε, ε < 3/(4μ−2), μ = (m+3)/2, and a local analysis of the non-neighbours of a vertex (bipartite, a clique lemma, an edge count against a Cauchy–Schwarz bound) gives a contradiction for μ ≥ 9, i.e. m ≥ 15. For m = 3 an all-Y matrix exists (circulant on Z₁₉), so a bound is needed. Theorem 1.7: for k = 2j − 1 the types are X = (m+2, 2^j, 1^(2m+1)) and Y = (m+1, 2^(m+1+j)) for m ≥ max(5j−1, 19) (and j = 3, m ≥ 15, by enumeration). If there is an X row, the X indices fall into classes of "twins" (no entries between them), each class has at most one partner class, and the entries 2 between X indices only join partners; a degree identity gives the class sizes, and a count of the arrows into Y indices with the AM–HM inequality gives a contradiction for m ≥ 5j−1 (this also gives a shorter proof of the X case of Theorem 1.6). If all rows are Y, an arrow between Y indices needs j even, so j odd is impossible at once; for j even and m odd the spectral argument of Theorem 1.6 goes through with h = j/2 in place of 1 (A = (m+1)I + 2T, T Tᵀ = μI + μJ − (μ−h)S, μ = (m+1+j)/2), for μ ≥ 14, 18, 6h when h = 2, 3, ≥ 4. Part (b) of Theorem 1.7 (version 6) replaces the local lemma on partner classes by a global argument: a triangle inequality for the entries between X indices (so classes of twins exist from m ≥ 3j − 2), a positive semidefinite matrix I − A + θD⁻¹ on the classes (A the adjacency matrix of the partner graph, D the class sizes, θ = (2j−1)/(m+2)), and the fact that every Y index is linked to exactly one of two partners, which makes the partner graph bipartite and fixes the sums r_P + r_Q = 2 − 4j; a test vector on a star around a largest class, corrected by the class sizes and combined with a Cauchy–Schwarz bound against the Y rows, then gives a contradiction. The last step is a finite test in exact arithmetic, done for j ≤ 15; it excludes X rows from about m ≥ 3j + 2 (odd j) or 4j − 1 (even j), instead of 5j − 1. Version 7 makes this work for all j: every Y index is joined by arrows to exactly 2M indices, which shows that the partner graph has one component with edges and, for odd j, fixes its size and y(m+1) = j(2j+1); the test then holds for m ≥ 3j (odd j) and m ≥ 4j (even j ≥ 6), proved by polynomial certificates in j and m. The row types are X and Y for m ≥ max(2j+4, 34). For all rows of type Y, version 7 adds a generalised clique lemma, a degree form of the Cauchy–Schwarz bound, a bound on the independence number of triangle-free graphs without an induced 2P₃ (sharp for the Clebsch graph), and a proof that the local graph is bipartite from μ > 3h (using a maximum independent set and two small eigenvalue tests), which lowers the bound on μ, for example to μ ≥ 13 for h = 2; for h ≥ 8 the condition ε < 2cos(2π/7) − 1 gives m ≥ max(4j+1, 81j/20 − 4).

**Limits.** In Theorem 1.1, m ≥ 3 is needed: for m = 1 the matrix exists. At the ends of the range of Theorem 1.4 the orbit matrix exists: for n = (m+1)² (λ = 0), A = (m+1) I, which for m = 1 comes from a collineation of order 3 of PG(2, 4); for n = (m+1)(m+3) = (m+2)² − 1 (λ = 2m+2), A = (m+2) I + Paley tournament whenever 4m+3 is a prime power, e.g. (n, m, p) = (15, 2, 13), (35, 4, 31), (48, 5, 43), and for m = 1 a collineation of order 7 of PG(2, 8). So for p = n − m prime and (m+1)² ≤ n ≤ (m+2)² + 1, the orbit matrix exists only at these two ends.

## Contents

- Paper: [`paper/main.pdf`](paper/main.pdf) (source `paper/main.tex`).
- Lean 4 formalization: [`lean/`](lean/). Theorem 1.1 for every m ≥ 3: `Plane26.Family.no_collineation` (`lean/Plane26/Family.lean`); Theorem 1.4: `Plane26.BandPlane.no_collineation` (`lean/Plane26/BandPlane.lean`); Theorem 1.6: `Plane26.Three.no_collineation` (`lean/Plane26/ThreeAllY.lean`); Theorem 1.7(a): `Plane26.Family7.no_collineation` (`lean/Plane26/Family7AllY.lean`); Theorem 1.7(c) for k ≡ 1 (mod 4): `Plane26.Family7.no_collineation_c1` (`lean/Plane26/Family7Odd.lean`). For m = 3 alone: main theorem `Plane26.no_collineation_order23_fixing_13_hand` in `lean/Plane26/HandProof.lean`, a formalization of the hand proof; `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound` (no `native_decide`, no `sorry`). An older version checks the computer search with one `native_decide`. See [`lean/README.md`](lean/README.md).
- Code: [`code/`](code/): `rowtypes.py` (row types in the proof of Theorem 1.1), `typelib.py`, `check_thm.py`, `types_line.py`, `typefree_map.py`, `vtypes2.py`, `controls2.py` (checks for Theorems 1.1 and 1.4), `enumA.c` (implementation 1, C, doubly lexical ordering), `isoA.py` (implementation 2, Python, isomorphism classes), `stages.py` (stage-by-stage comparison), `posctl.py` / `canon7.py` (positive controls in PG(2, q)), `thm16_types.py`, `thm16_local.py`, `thm16_count.py`, `thm16_digraphs.c`, `thm16_allY.py` (checks for Theorem 1.6), `thm17_types.py`, `thm17_xrows.py`, `thm17_allY.py`, `thm17_global.py`, `thm17_lemL.py`, `thm17_mtype.py`, `thm17_allY_sharp.py`, `thm17_general.py`, `thm17_evenj_cert.py`, `thm17_evenj_exact.py`, `thm17_table.py` (checks for Theorem 1.7); expected outputs in `code/expected/`.

## Reproduction

Lean (Lean 4 v4.37.0-rc1, Mathlib v4.37.0-rc1):

```
cd lean
lake exe cache get
lake build Plane26.HandProof   # hand-proof version, about 1 min after the cache
lake build                     # everything, about 5 min (3.5 min of it is native_decide in Main.lean)
```

Checks for Theorems 1.1 and 1.4 (Python 3 with sympy; seconds each, `typefree_map.py` about 3 min):

```
cd code
mkdir -p out
gcc -O2 -o enumA enumA.c
python check_thm.py > out/check_thm.txt
python types_line.py 1 20 > out/types_line_1.txt
python vtypes2.py line 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 > out/vtypes2_line.txt
python vtypes2.py band 60 > out/vtypes2_band.txt
python controls2.py > out/controls2.txt
python typefree_map.py 19 6 > out/typefree_map.txt
./enumA 13 11 14 8 > out/enumA_13_11_14_8.txt               # m = 2: 0 solutions
```

Checks for Theorem 1.6 (gcc; Python 3 with numpy, sympy and ortools; seconds each, `thm16_local.py full` about 5 min, `thm16_digraphs` about a minute in all):

```
cd code
python thm16_types.py > out/thm16_types.txt
python thm16_count.py > out/thm16_count.txt
python thm16_local.py full 12 15 16 20 26 > out/thm16_local_full.txt
python thm16_local.py threshold 5 6 7 > out/thm16_local_threshold.txt
gcc -O2 -o thm16_digraphs thm16_digraphs.c
./thm16_digraphs 7 7 13 1                                   # y = 7, all conditions, m >= 13: 0 survivors (see run.sh for all runs)
python thm16_allY.py > out/thm16_allY.txt
```

Checks for Theorem 1.7 (Python 3 with numpy, sympy and ortools; under a minute each, `thm17_global.py` and `thm17_evenj_cert.py` about 2 min, `thm17_allY_sharp.py` about 8 min, `thm17_evenj_exact.py` about 6 min, `thm17_table.py` about 15 min; `thm17_allY_sharp.py` and `thm17_evenj_exact.py` need only the standard library, `thm17_general.py` and `thm17_evenj_cert.py` only sympy):

```
cd code
python thm17_types.py > out/thm17_types.txt
python thm17_xrows.py > out/thm17_xrows.txt
python thm17_allY.py > out/thm17_allY.txt
python thm17_global.py > out/thm17_global.txt     # Theorem 1.7(b): global argument, about 2 min
python thm17_lemL.py 3 4 5 > out/thm17_lemL.txt
python thm17_mtype.py 3 14 > out/thm17_mtype.txt
python thm17_allY_sharp.py 2 40 > out/thm17_allY_sharp.txt   # all rows Y: mu0(h), h = 2..40, about 8 min
python thm17_general.py > out/thm17_general.txt     # Theorem 1.7(c): certificates for all j, under a minute
python thm17_evenj_cert.py > out/thm17_evenj_cert.txt     # Theorem 1.7(c), k = 3 mod 4: certificates of Section 6.7, about 2 min
python thm17_evenj_exact.py > out/thm17_evenj_exact.txt   # Theorem 1.7(c), k = 3 mod 4: finite steps of Section 6.7, about 6 min
python thm17_table.py > out/thm17_table.txt       # bounds m_k, (c) and Table 1, about 15 min
```

Computer search for m = 3 (gcc; Python 3 with numpy, networkx):

```
cd code
python rowtypes.py > out/rowtypes.txt                       # seconds
gcc -O2 -o enumA enumA.c
./enumA 17 14 22 10 > out/enumA_17_14_22_10.txt            # about 20 s: 26,350 nodes, 0 solutions
python isoA.py 17 14 22 10 > out/isoA_17_14_22_10.log      # about 1 h: classes 3, 27, …, 1, 0
./enumA 17 14 22 10 17 0 1 > out/nodes.txt
python stages.py 17 14 22 10 out/nodes.txt isoA_out > out/stages.txt   # about 1.5 h
```

`bash code/run.sh` runs all of these and the positive controls (a few minutes more); compare with `code/expected/`. For version 8 the outputs of `thm17_allY_sharp.py`, `thm17_evenj_cert.py`, `thm17_evenj_exact.py` and `thm17_table.py` were produced on 2026-12-15; for version 7 the output of `thm17_general.py` was produced on 2026-12-14; for version 6 the outputs of `thm17_global.py`, `thm17_lemL.py`, `thm17_mtype.py` were produced on 2026-12-14; for version 5 the outputs of the other Theorem 1.7 scripts were produced on 2026-12-14; for version 4 all other outputs were reproduced on 2026-12-14, except the two long runs for m = 3 (`isoA.py 17 14 22 10` and `stages.py`), whose code and expected outputs are unchanged since version 1 (times on one core of a shared machine). Paper: `make -C paper` (latexmk).

## Related repositories

- [projective-planes-order-2p-collineations](https://github.com/yudaikobayashi/projective-planes-order-2p-collineations): no elation of order p in a projective plane of order 2p (Hadamard matrix argument), and the centraliser of a collineation of order p.
- [projective-plane-order-26-cigic-conjecture](https://github.com/yudaikobayashi/projective-plane-order-26-cigic-conjecture): Cigić's conjecture for the projective plane of order 26 and the 11 possible orders of its collineation group.

## How to cite

```bibtex
@misc{Kobayashi2026subplane,
  author       = {Yudai Kobayashi},
  title        = {Collineations of prime order $n-m$ fixing a subplane of order $m$ in projective planes of order $(m+2)^2+1$},
  year         = {2026},
  howpublished = {\url{https://github.com/yudaikobayashi/projective-planes-subplane-fixing-collineations}},
  version      = {8},
  note         = {Version 8. Not peer reviewed}
}
```

Machine-readable: [`CITATION.cff`](CITATION.cff).

## Licence

Paper and text: CC BY 4.0 (attribution required). Code and Lean: MIT. See [`LICENSE`](LICENSE), [`code/LICENSE`](code/LICENSE), [`lean/LICENSE`](lean/LICENSE).

## References

- V. Cigić, A study of the full collineation group of the projective plane of order 26, *Publ. Inst. Math. (Beograd) (N.S.)* 40(54) (1986), 153–159.
- R. H. Bruck and H. J. Ryser, The nonexistence of certain finite projective planes, *Canad. J. Math.* 1 (1949), 88–93.
- P. Dembowski, Verallgemeinerungen von Transitivitätsklassen endlicher projektiver Ebenen, *Math. Z.* 69 (1958), 59–89 (relevant part read).
- A. Lubiw, Doubly lexical orderings of matrices, *SIAM J. Comput.* 16 (1987), 854–879.
- R. Roth, Collineation groups of finite projective planes, *Math. Z.* 83 (1964), 409–421.
