#!/bin/bash
# All runs reported in the paper. Outputs go to out/; compare with expected/.
# Requirements: gcc, Python 3 with numpy, networkx, sympy and ortools.
set -e
cd "$(dirname "$0")"
mkdir -p out

# Row types in the proof of Theorem 1.1 (seconds).
python rowtypes.py > out/rowtypes.txt
gcc -O2 -o enumA enumA.c

# Checks for Theorems 1.1 and 1.4 (paper, Section 8). Seconds each, typefree_map.py about 3 min.
python check_thm.py > out/check_thm.txt
python types_line.py 1 20 > out/types_line_1.txt                 # requires sympy
python vtypes2.py line 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 > out/vtypes2_line.txt
python vtypes2.py band 60 > out/vtypes2_band.txt
python controls2.py > out/controls2.txt
python typefree_map.py 19 6 > out/typefree_map.txt
# m = 2 on lam = 2m+4 (13 x 13, A A^T = 17I + 8J): no solution (paper, Remark 3.5).
./enumA 13 11 14 8 > out/enumA_13_11_14_8.txt

# Checks for Theorem 1.6 (paper, Sections 5 and 8): n = (m+2)^2 + 3, lam = 2m+6, m >= 12.
python thm16_types.py > out/thm16_types.txt                        # row types (Lemma 5.2), seconds
python thm16_count.py > out/thm16_count.txt                        # Lemmas 5.8, 5.9, 5.11, Remark 5.13; seconds; sympy
python thm16_local.py full 12 15 16 20 26 > out/thm16_local_full.txt  # Lemmas 5.4-5.7, a few minutes; ortools
python thm16_local.py threshold 5 6 7 > out/thm16_local_threshold.txt
# Lemma 5.12 (y = 5, 6, 7 Y indices): oriented graphs on y vertices, conditions (L), (N), (Pi); about a minute.
# Arguments: y, conditions (1 = L, 2 = N, 4 = Pi), least m, symmetry reduction (1) or all labelled graphs (0).
gcc -O2 -o thm16_digraphs thm16_digraphs.c
{
  echo "== all three conditions, m >= 13: no survivors"
  for y in 1 2 3 4 5 6 7; do ./thm16_digraphs $y 7 13 1; done
  for y in 1 2 3 4 5 6; do ./thm16_digraphs $y 7 13 0; done
  echo "== the conditions used in the proof: no survivors"
  ./thm16_digraphs 5 5 13 0
  ./thm16_digraphs 6 3 13 0
  ./thm16_digraphs 7 3 13 1
  echo "== positive controls: survivors"
  ./thm16_digraphs 5 3 13 0
  ./thm16_digraphs 6 5 13 0
  for y in 3 4 5 6 7; do ./thm16_digraphs $y 7 1 1; done
} > out/thm16_digraphs.txt
python thm16_allY.py > out/thm16_allY.txt                         # all rows of type Y (Section 5.4), seconds

# Checks for Theorem 1.7 (paper, Sections 6 and 8): n = (m+2)^2 + k, k = 2j - 1 >= 5, lam = 2m+2+2j.
python thm17_types.py > out/thm17_types.txt                        # row types (Lemma 6.2), seconds
python thm17_xrows.py > out/thm17_xrows.txt                        # rows of type X (Lemmas 6.4-6.7), cases; under a minute; sympy, ortools
python thm17_allY.py > out/thm17_allY.txt                          # all rows of type Y (Section 6.3), seconds; numpy, sympy
# Theorem 1.7(b) (version 6, Sections 6.4 and 6.5).
python thm17_global.py > out/thm17_global.txt                      # global argument for X rows (Lemmas 6.17, 6.20), about 2 min; numpy
python thm17_lemL.py 3 4 5 > out/thm17_lemL.txt                    # Lemma 6.18(b) as a local CP-SAT model, under a minute; ortools
python thm17_mtype.py 3 14 > out/thm17_mtype.txt                   # row types for j = 3..14 (second enumeration), seconds
python thm17_allY_sharp.py 2 40 > out/thm17_allY_sharp.txt         # all rows of type Y, mu0(h) for h = 2..40 (Section 6.5), about 8 min
python thm17_general.py > out/thm17_general.txt                    # Theorem 1.7(c): certificates for all j (Section 6.6), under a minute; sympy
# Theorem 1.7(c) for k = 3 mod 4 (version 8, Section 6.7): rows of type X for even j and m >= 3j.
python thm17_evenj_cert.py > out/thm17_evenj_cert.txt              # certificates (sympy), about two minutes
python thm17_evenj_exact.py > out/thm17_evenj_exact.txt            # exact tests and controls, about 6 min
python thm17_table.py > out/thm17_table.txt                        # bounds m_k and (c), cases of Table 1; about 15 min

# Implementation 1 (about 20 s): node counts per number of rows, 0 solutions.
./enumA 17 14 22 10 > out/enumA_17_14_22_10.txt

# Implementation 2 (about 1 h; resumable, per-stage classes in isoA_out/).
python isoA.py 17 14 22 10 > out/isoA_17_14_22_10.log

# Stage-by-stage comparison: classes of the nodes of implementation 1 = classes of implementation 2.
./enumA 17 14 22 10 17 0 1 > out/nodes.txt
python stages.py 17 14 22 10 out/nodes.txt isoA_out > out/stages.txt   # about 1.5 h

# Positive controls: subgroups of Singer groups of PG(2,9), PG(2,7), PG(2,11).
./enumA 13 10 6 7 13 1000000 > out/enum_9_7.txt      # PG(2,9), order 7   (about 1 min)
./enumA 7 10 12 13 7 1000000 > out/enum_9_13.txt     # PG(2,9), order 13
./enumA 3 8 18 19 3 1000000 > out/enum_7_19.txt      # PG(2,7), order 19
./enumA 7 12 18 19 7 1000000 > out/enum_11_19.txt    # PG(2,11), order 19
python isoA.py 7 10 12 13 > out/isoA_7_10_12_13.log
{
  for a in "9 7" "9 13" "7 19" "11 19"; do
    set -- $a
    echo "== PG(2,$1), subgroup of order $2"
    python posctl.py $1 $2 out/enum_$1_$2.txt
  done
  echo "== PG(2,9)/Z13: enumA vs isoA classes"
  python canon7.py 7 out/enum_9_13.txt out/isoA_7_10_12_13.log
} > out/posctl.txt

# m = 1: the matrix of the remark on m = 1 (paper, Section 3) exists (9 x 9, A A^T = 10I + 6J); 2 doubly lexical solutions.
./enumA 9 8 8 6 9 10 > out/enum_m1_9_8_8_6.txt
