# Search code

The theorem of the paper is proved by hand; `rowtypes.py` gives the row types used in the proof, and the other programs give the computer confirmation for m = 3. There the target is a 17 × 17 non-negative integer matrix A with all row and column sums 14 and A Aᵀ = AᵀA = 26 I + 10 J (Section 4 of the paper). The programs take general parameters `NN K H L`: an NN × NN matrix, every row and column with sum K and sum a(a−1) = H, distinct rows and distinct columns with inner product L. The target is `17 14 22 10`.

- `rowtypes.py`: the row types in the proof of the theorem (direct enumeration for m <= 60; the estimate of the paper for 11 <= m <= 200000).
- `enumA.c`: implementation 1 (C, depth-first, doubly lexical ordering). `enumA NN K H L [maxdepth] [maxprint] [dump]` prints the number of nodes per number of rows and the solutions; with `dump` = 1 it also prints every node.
- `isoA.py`: implementation 2 (Python, breadth-first, one representative per class of partial matrices under row and column permutations). Writes the classes of each stage to `isoA_out/` and resumes from there if interrupted.
- `stages.py`: sorts the nodes of `enumA` into classes and checks, stage by stage, that they are exactly the classes of `isoA`.
- `posctl.py`: positive control. Builds the orbit matrix of a subgroup of a Singer group of PG(2, q), checks the equations, and looks it up among the solutions of `enumA`.
- `canon7.py`: brute-force canonical forms for 7 × 7 matrices; compares the solutions of `enumA` and `isoA` for PG(2, 9) and the subgroup of order 13.
- `run.sh`: all runs; outputs go to `out/`.
- `expected/`: the outputs of the runs reported in the paper.

Requirements: gcc; Python 3 with numpy and networkx (tested with Python 3.12.10, numpy 2.5.2, networkx 3.7, gcc 16.1 MinGW-w64).

    bash run.sh

Expected results (`expected/`):

- `rowtypes.txt`: rows of type Z exist only for m = 3, 4, 6, 7, 8.

- `enumA_17_14_22_10.txt`: 26,350 nodes, 37 with 13 rows, none with 14; `solutions 0`.
- `isoA_17_14_22_10.log`: 3, 27, 270, 1184, 1412, 415, 129, 73, 32, 18, 9, 4, 1, 0 classes with 1, …, 14 rows; `no completion: no matrix exists`.
- `stages.txt`: `all stages agree: True` (about 1.5 hours on a shared machine).
- `posctl.txt`: the real orbit matrix is found in all four controls; 5 classes for PG(2, 9) / Z13 in both programs.
- `enum_m1_9_8_8_6.txt`: for m = 1 the matrix exists (2 solutions in doubly lexical order).

Source licence: MIT (`LICENSE` in this directory).
