# Lean: no collineation of order 23 fixing a subplane of order 3 in a plane of order 26

Lean 4 (`leanprover/lean4:v4.37.0-rc1`) + Mathlib (`v4.37.0-rc1`). Case m = 3 of Theorem 1.1 of the paper (`../paper/main.pdf`).
Status: complete, no `sorry`; `lake build` passes.

There are two proofs of the same statement. The **hand-proof version** (`Plane26/HandProof.lean`) is the main one: it formalises the proof of the paper for m = 3 and uses only the standard axioms. The **search version** (`Plane26/Main.lean`) checks the computer search instead, with one `native_decide`.

## Main statement (hand-proof version)

```lean
theorem Plane26.no_collineation_order23_fixing_13_hand {P L : Type*} [Fintype P] [Fintype L]
    (pl : ProjectivePlane P L 26) (σ : Collineation pl) (hσP : σ.toP ^ 23 = 1)
    (hσL : σ.toL ^ 23 = 1) (hf : σ.fixedPts.card = 13) : False
```

```
#print axioms Plane26.no_collineation_order23_fixing_13_hand
  [propext, Classical.choice, Quot.sound]
```

A projective plane of order 26 has no collineation `σ` with `σ^23 = 1` and exactly 13 fixed points.
(Since `σ^23 = 1` and 13 fixed points force `σ ≠ 1`, `σ` has order exactly 23. A collineation of
order 23 with 13 fixed points is the case "fixed subplane of order 3"; the formalisation does not
need to know that the fixed structure is a subplane: it derives what it uses from `f = 13`.)

## What is proved

1. **Derivation of the orbit matrix** (`Plane26/Derivation.lean`), from the plane axioms and the
   definition of a collineation (`Plane26/Basic.lean`):
   - 13 fixed lines; every fixed line carries exactly 4 fixed points, every fixed point lies on
     exactly 4 fixed lines (counting modulo 23);
   - each fixed line carries 23 non-fixed points forming one orbit; these sets are disjoint; the
     remaining 703 − 13 − 13·23 = 391 points ("free points", on no fixed line) form 17 orbits;
     dually 17 orbits of free lines;
   - for representatives `q_l` (free point orbits) and `m_k` (free line orbits),
     `A k l = #{t ∈ ℤ/23 : σ^t q_l ∈ m_k}` has row and column sums 14 and
     `A Aᵀ = Aᵀ A = 26 I + 10 J` (`orbit_matrix_exists`; double counting; columns via the dual plane).
2. **No such matrix, by hand** (`Plane26/HandProof.lean`, `Plane26.Hand.no_sol : ¬ ∃ A, IsSol A`),
   following the proof of Theorem 1.1 of the paper with m = 3. Columns are handled through
   `IsSol.transpose`.
   1. Row types (`types`): entries ≤ 5; the row sum 14, the sum of squares 36 and one product bound
      (a 4 and a 3 in one row would give a column inner product ≥ 12 > 10) leave exactly
      X = {5, 2, 1^7}, Y = {4, 2^5} and Z = {3^3, 2^2, 1}.
   2. At most one Y row (`Y_unique`): two Y rows have inner product ≡ 0 (mod 4), but it must be 10.
   3. No Z row (`noZ`). Let `i` be a Z row with its 1 in column `e`, and `R` the Z rows with a 1 in
      `e`. A row sharing a 3-column with `i` lies in `R`; counting the 3s in the three 3-columns of
      `i` gives `#R ≥ 6`. Two rows of `R` meet in `e`, and the remaining 9 of their inner product is
      a sum of products from {4, 6, 9}, so a 2 of one row of `R` faces a 0 in every other row of `R`.
      Hence each column has `3·#(2s of R) + #(3s of R) ≤ 3`; summing over the 17 columns,
      `9·#R ≤ 51`, a contradiction. (This counting replaces the Fano-plane picture of the paper.)
   4. Complement lemma (`cover`): if the X row `a` has its 2 where the X row `b` has its 5, their
      supports (9 columns each) meet only there and cover all 17 columns. Consequence (`twoCol`):
      the 2 of every X row lies in a non-X column.
   5. Count (`no_sol`): every row and column is X or Y, at most one is Y; so all X rows (at least
      16) have their 2 in the single Y column, which has only five 2s.
3. The main theorem combines 1 and 2.

Assumed (not formalised):

- The reduction of V. Cigić, *A study of the full collineation group of the projective plane of
  order 26*, Publ. Inst. Math. (Beograd) (N.S.) 40(54) (1986) 153–159: a collineation of order 23 of a
  plane of order 26 fixes exactly a subplane of order 3, i.e. has exactly 13 fixed points. With it,
  the theorem says that a plane of order 26 has no collineation of order 23.
- The structure `ProjectivePlane` lists the counting properties (`n + 1` points per line, `n + 1`
  lines per point, `n² + n + 1` points and lines) as axioms together with the two incidence axioms
  (as in [projective-plane-order-18-lean](https://github.com/yudaikobayashi/projective-plane-order-18-lean)).

## Search version (secondary)

`Plane26/Main.lean` proves `Plane26.no_collineation_order23_fixing_13` (same statement) by checking
the computer search:

- `Plane26/SearchSpec.lean`: among all row/column permutations of a solution, the lexicographically
  largest one is "doubly lexical" (`exists_DL`, proved directly); the rows of a doubly lexical
  solution pass every pruning test of the search (`no_sol_of_check : noSolution = true → ¬ ∃ A, IsSol A`).
- `Plane26/Search.lean`: the search (plain Lean). It reproduces the node counts of `../code/enumA.c`
  per row level (1, 3, 49, 896, 6629, 11363, 4420, 1200, 664, 417, 322, 225, 124, 37, 0).
- `noSolution_true : noSolution = true` is proved by `native_decide`, which adds the auxiliary axiom
  `Plane26.noSolution_true._native.native_decide.ax_1_1` (trust in the Lean compiler):

```
#print axioms Plane26.no_collineation_order23_fixing_13
  [propext, Classical.choice, Quot.sound, Plane26.noSolution_true._native.native_decide.ax_1_1]
```

A kernel-only `decide` is out of reach (about 1.7·10⁷ candidate tests).

## Theorem 1.7(c) for k ≡ 1 (mod 4)

`Plane26/Family7Odd.lean` formalises Theorem 1.7(c) of the paper in the case `k ≡ 1 (mod 4)`:

```lean
theorem Plane26.Family7.no_collineation_c1 {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}
    (pl : ProjectivePlane P L n) (σ : Collineation pl) (k m p : ℕ) [Fact p.Prime]
    (hk : k % 4 = 1) (hk13 : 13 ≤ k) (hmk : 3 * (k + 1) ≤ 2 * m) (hn : n = (m + 2) ^ 2 + k)
    (hp : p = n - m) (hσ : σ.toP ^ p = 1) (hσ1 : σ.toP ≠ 1)
    (S : Finset P) (T : Finset L) (hS : BandPlane.IsSubplane pl S T m)
    (hfix : ∀ x ∈ S, σ.toP x = x) : False
```

```
#print axioms Plane26.Family7.no_collineation_c1
  [propext, Classical.choice, Quot.sound]
```

The orbit matrix part is `Plane26.Family7Odd.no_matrix` (`k = 2j - 1`, odd `j ≥ 7`, `m ≥ 3j`).

| Paper | Lean |
|---|---|
| Lemma `l:famtypes2` (row types for `m ≥ 3(k+1)/2`) | `Family7Odd.types`, `arith17`, `arith_poly` |
| Lemmas `l:famtri`, `l:famtwo`(b) (classes, no partner triangle) | `Family7Odd.NF.tri_ineq`, `no_tri`, `hyp` |
| Lemma `l:famgram` (Gram identity; `r(u)` is the class size minus the number of partners) | `Family7Odd.NF.gram`, `quad_nonneg`, `ClassTest.Hyp.rs_eq` |
| Lemmas `l:famy0`, `l:famy1`, `l:famtest` (test vector, bound `V`) | `ClassTest.Hyp.quad_zeta`, `ClassTest.famtest_bound`, `ClassTest.Hyp.test_le` |
| Lemma `l:famrel`(b) (no arrow between `Y` indices, odd `j`) | `Family7Odd.NF.YY_zero` |
| Lemma `l:famlink` (links to `Y` indices) | `Family7Odd.NF.sX_link`, `link_all`, `link_xor`, `card_link` |
| Lemma `l:famA` (`y(m+1) = j(2j+1)`) | `Family7Odd.NF.famA` |
| Lemma `l:famy0all`, Proposition `p:famall`(a) (the test for all `j`; penalty for `σ = +1`) | `Family7Odd.NF.no_X`, `penalty`, `Cert17.passA`, `passB`, `passC` |
| Section `s:famY` for odd `j` (all rows `Y`) | `Family7Odd.no_allY` |

The sympy certificates of the paper are replaced by polynomial identities in `J, t ≥ 0`
(`j = j0 + J`, `m = 3j + t`) with positive coefficients, proved by `ring` and `positivity`
(`Plane26/Cert17.lean`); for `σ = +1` and `j = 7, …, 15` the finitely many `(m, y)` are checked in
exact arithmetic by `norm_num`. Part (b) and the case `k ≡ 3 (mod 4)` of part (c) are not formalised.

## Files

| File | Content |
|---|---|
| `Plane26/Basic.lean` | planes, collineations, orbit representatives |
| `Plane26/Derivation.lean` | fixed structure and the orbit matrix |
| `Plane26/HandProof.lean` | **main**: hand proof of `¬ ∃ A, IsSol A` and the main theorem (standard axioms only) |
| `Plane26/SearchSpec.lean` | `IsSol`, doubly lexical normal form, correctness of the search |
| `Plane26/Search.lean` | the search (plain Lean, no Mathlib) |
| `Plane26/Main.lean` | `native_decide` step and the search version of the main theorem |
| `Plane26/ClassTest.lean` | the class matrix `Φ`, the test vector and the bound of Lemma `l:famtest` (abstract) |
| `Plane26/Cert17.lean` | polynomial certificates for Theorem 1.7(c), `k ≡ 1 (mod 4)` |
| `Plane26/Cert17Pass.lean` | the inequalities of Proposition `p:famall`(a) for natural `j`, `m`, `y` |
| `Plane26/Family7Odd.lean` | Theorem 1.7(c) for `k ≡ 1 (mod 4)` (`Family7.no_collineation_c1`) |
| `tools/` | C models of the search used to choose the pruning (`filt2.c`) and to compare node counts with `../code/enumA.c` |

## Build

```
lake exe cache get        # downloads the Mathlib build
lake build Plane26.HandProof   # hand-proof version: about 1 minute after the cache
lake build                # everything: about 5 minutes, of which about 3.5 minutes is the native_decide in Main.lean
```

Measured on 2026-12-14 (Windows, low priority, shared machine). The hand-proof version does not
import `Main.lean`.

Licence: MIT (`LICENSE` in this directory).
