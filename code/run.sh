#!/bin/bash
# All runs reported in the paper. Outputs go to out/; compare with expected/.
# Requirements: gcc, Python 3 with numpy and networkx.
set -e
cd "$(dirname "$0")"
mkdir -p out

# Row types in the proof of the main theorem (seconds).
python rowtypes.py > out/rowtypes.txt
gcc -O2 -o enumA enumA.c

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
