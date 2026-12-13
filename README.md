# Projective planes with no collineation of prime order n − m fixing a subplane of order m (an infinite family, including order 23 in a plane of order 26; Lean 4 formalization)

**Main theorem (Theorem 1.1).** Let m ≥ 3 be odd, n = (m+2)² + 1, and suppose that p = n − m is prime. Then a projective plane of order n has no collineation of order p that fixes a subplane of order m pointwise.

In words: for an infinite family of orders n (26, 122, 530, 1226, 5042, …), a projective plane of order n has no collineation of prime order n − m that fixes a subplane of order m pointwise, where n − 1 is the square of m + 2. The first case answers a question of Cigić (1986): a projective plane of order 26 has no collineation of order 23 (Corollary 1.2), so the collineation group of a projective plane of order 26 is a {3, 5, 13}-group, as Cigić conjectured (Corollary 1.3; the Cigić conjecture is treated in [projective-plane-order-26-cigic-conjecture](https://github.com/yudaikobayashi/projective-plane-order-26-cigic-conjecture)).

Why it matters: the existence of a projective plane of order 26 is open, and only partial information on its collineations was known; this result settles the case of order 23 left open since 1986, and it does so for an infinite family of orders with a short proof by hand, which is also formalised in Lean 4 for n = 26.

> **Status.** **Not peer reviewed.** The theorem has a proof by hand (in the paper), re-derived and checked separately.
> For m = 3 (n = 26, p = 23) it was also confirmed by an exhaustive computer search with two separately written programs that agree at every stage, and by a Lean 4 formalization of the proof that uses only the standard axioms.
> Novelty checked by a search of the literature we could access; we found no earlier statement of the theorem or of a proof of Cigić's conjecture.
> Most derivations, programs and the formalization were made by AI (Claude, Anthropic) under the author's direction. The result does not decide whether a projective plane of order 26 exists.

## Terms

- A **projective plane of order n** has n² + n + 1 points and as many lines; every line has n + 1 points, every point is on n + 1 lines, two points span one line and two lines meet in one point. A **subplane** of order m is a set of points and lines that is itself a projective plane of order m.
- A **collineation** is a permutation of the points that maps lines to lines.
- The **orbit matrix** of a collineation σ of prime order records, for each σ-orbit of lines and each σ-orbit of points, how many points of the orbit lie on a line of the orbit. Here (Lemma 2.2 of the paper) the part for the orbits without fixed points is a (4m+5) × (4m+5) non-negative integer matrix A with row and column sums 3m+5 and A Aᵀ = AᵀA = n I + (2m+4) J. The proof shows that A does not exist.

## Results

Numbers as in the paper ([`paper/main.pdf`](paper/main.pdf)).

- **Theorem 1.1.** Let m ≥ 3 be odd, n = (m+2)² + 1, and p = n − m prime. A projective plane of order n has no collineation of order p fixing a subplane of order m pointwise. Cases (m, n, p) = (3, 26, 23), (9, 122, 113), (21, 530, 509), (33, 1226, 1193), (69, 5042, 4973), …; in each, n is not excluded by Bruck–Ryser.
- **Corollary 1.2.** A projective plane of order 26 has no collineation of order 23. (By Cigić, such a collineation fixes a subplane of order 3.)
- **Corollary 1.3.** The collineation group of a projective plane of order 26 is a {3, 5, 13}-group (Cigić's conjecture).

*Proof idea.* Row and column sums and the equation A Aᵀ = n I + (2m+4) J leave three row types; parity allows at most one row of the second type, a short counting argument excludes the third, and a complement property of that type (which holds exactly on the curve n = (m+2)² + 1) gives a contradiction.

**Limits.** m ≥ 3 is needed: for m = 1 the matrix exists. On the nearby curve n = (m+1)(m+3) the orbit matrix exists whenever 4m+3 is a prime power (A = (m+2) I + Paley tournament), e.g. (n, m, p) = (15, 2, 13), (35, 4, 31), (48, 5, 43), so there the method gives no contradiction.

## Contents

- Paper: [`paper/main.pdf`](paper/main.pdf) (source `paper/main.tex`).
- Lean 4 formalization for n = 26: [`lean/`](lean/). Main theorem `Plane26.no_collineation_order23_fixing_13_hand` in `lean/Plane26/HandProof.lean`, a formalization of the hand proof; `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound` (no `native_decide`, no `sorry`). An older version checks the computer search with one `native_decide`. See [`lean/README.md`](lean/README.md).
- Code: [`code/`](code/): `rowtypes.py` (row types in the proof), `enumA.c` (implementation 1, C, doubly lexical ordering), `isoA.py` (implementation 2, Python, isomorphism classes), `stages.py` (stage-by-stage comparison), `posctl.py` / `canon7.py` (positive controls in PG(2, q)); expected outputs in `code/expected/`.

## Reproduction

Lean (Lean 4 v4.37.0-rc1, Mathlib v4.37.0-rc1):

```
cd lean
lake exe cache get
lake build Plane26.HandProof   # hand-proof version, about 1 min after the cache
lake build                     # everything, about 5 min (3.5 min of it is native_decide in Main.lean)
```

Computer search (gcc; Python 3 with numpy, networkx):

```
cd code
python rowtypes.py > out/rowtypes.txt                       # seconds
gcc -O2 -o enumA enumA.c
./enumA 17 14 22 10 > out/enumA_17_14_22_10.txt            # about 20 s: 26,350 nodes, 0 solutions
python isoA.py 17 14 22 10 > out/isoA_17_14_22_10.log      # about 1 h: classes 3, 27, …, 1, 0
./enumA 17 14 22 10 17 0 1 > out/nodes.txt
python stages.py 17 14 22 10 out/nodes.txt isoA_out > out/stages.txt   # about 1.5 h
```

`bash code/run.sh` runs these and the positive controls (a few minutes more); compare with `code/expected/`. All outputs were reproduced on 2026-12-14 (times on one core of a shared machine). Paper: `make -C paper` (latexmk).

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
  note         = {Not peer reviewed}
}
```

Machine-readable: [`CITATION.cff`](CITATION.cff).

## Licence

Paper and text: CC BY 4.0 (attribution required). Code and Lean: MIT. See [`LICENSE`](LICENSE), [`code/LICENSE`](code/LICENSE), [`lean/LICENSE`](lean/LICENSE).

## References

- V. Cigić, A study of the full collineation group of the projective plane of order 26, *Publ. Inst. Math. (Beograd) (N.S.)* 40(54) (1986), 153–159.
- R. H. Bruck and H. J. Ryser, The nonexistence of certain finite projective planes, *Canad. J. Math.* 1 (1949), 88–93.
- A. Lubiw, Doubly lexical orderings of matrices, *SIAM J. Comput.* 16 (1987), 854–879.
