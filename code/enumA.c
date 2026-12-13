/* enumA.c -- implementation 1 (C, depth-first, doubly lexical symmetry breaking).
   Enumerate NN x NN nonnegative integer matrices A with
     every row and every column:  sum a = K,  sum a(a-1) = H   (so sum a^2 = K + H)
     any two distinct rows / columns: inner product L.
   i.e. A A^T = A^T A = (K+H-L) I + L J with row and column sums K.
   Target case (n = 26, order 23, PG(2,3) fixed): NN=17 K=14 H=22 L=10  ->  A A^T = 26 I + 10 J.
   Symmetry breaking: doubly lexical order (rows strictly lex decreasing -- rows are distinct
   because K+H != L --, columns lex non-increasing, enforced by column-class refinement).
   Valid: every real matrix has a doubly lexical ordering (A. Lubiw, SIAM J. Comput. 16 (1987) 854-879).
   Usage: enumA NN K H L [maxdepth] [maxprint] [dump]
   Prints node counts per row level and solutions (up to maxprint, default 5).
   If dump is 1, also prints every node (partial matrix) as a line "NODE k row_1 ... row_k"
   (used by stages.py to compare with isoA.py stage by stage). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 40
static int NN, K, H, L, VMAX;
static int A[MAXN][MAXN];
static int cs[MAXN], ch[MAXN], cip[MAXN][MAXN];
static long long cnt[MAXN + 1];
static long long nsol = 0, maxprint = 5;
static int maxdepth;
static int dump = 0;
static int IPR[MAXN][MAXN]; /* IPR[k][r]: partial inner product of row k (being built) with row r */

static void row_rec(int k, int j, int s, int h, int tight);

static int minh_spread(int s, int R) { /* min sum b(b-1) for nonneg ints b_1..b_R summing to s */
    int q = s / R, r = s % R;
    return (R - r) * q * (q - 1) + r * (q + 1) * q;
}

static void search(int k) {
    cnt[k]++;
    if (dump && k > 0) {
        printf("NODE %d", k);
        for (int i = 0; i < k; i++) { printf(" "); for (int j = 0; j < NN; j++) printf("%d", A[i][j]); }
        printf("\n");
    }
    if (k == NN) {
        for (int j = 0; j < NN; j++) if (cs[j] != K || ch[j] != H) return;
        for (int a = 0; a < NN; a++) for (int b = a + 1; b < NN; b++) if (cip[a][b] != L) return;
        nsol++;
        if (nsol <= maxprint) {
            printf("SOLUTION %lld\n", nsol);
            for (int i = 0; i < NN; i++) { for (int j = 0; j < NN; j++) printf("%d", A[i][j]); printf("\n"); }
            fflush(stdout);
        }
        return;
    }
    if (k >= maxdepth) return;
    int R = NN - k;
    for (int j = 0; j < NN; j++) {
        int sp = K - cs[j], hp = H - ch[j];
        if (sp < 0 || hp < 0) return;
        if (minh_spread(sp, R) > hp) return;
        if (sp == 0 && hp != 0) return;
    }
    for (int r = 0; r < k; r++) IPR[k][r] = 0;
    row_rec(k, 0, 0, 0, k > 0);
}

static void row_rec(int k, int j, int s, int h, int tight) {
    if (j == NN) {
        if (s != K || h != H) return;
        if (tight) return; /* equal to previous row */
        for (int r = 0; r < k; r++) if (IPR[k][r] != L) return;
        for (int a = 0; a < NN; a++) { cs[a] += A[k][a]; ch[a] += A[k][a] * (A[k][a] - 1); }
        for (int a = 0; a < NN; a++) if (A[k][a]) for (int b = a + 1; b < NN; b++) cip[a][b] += A[k][a] * A[k][b];
        search(k + 1);
        for (int a = 0; a < NN; a++) if (A[k][a]) for (int b = a + 1; b < NN; b++) cip[a][b] -= A[k][a] * A[k][b];
        for (int a = 0; a < NN; a++) { cs[a] -= A[k][a]; ch[a] -= A[k][a] * (A[k][a] - 1); }
        return;
    }
    int vmax = VMAX;
    if (K - s < vmax) vmax = K - s;
    if (j > 0) { /* column class refinement: columns j-1, j equal in rows 0..k-1 */
        int same = 1;
        for (int r = 0; r < k; r++) if (A[r][j] != A[r][j - 1]) { same = 0; break; }
        if (same && A[k][j - 1] < vmax) vmax = A[k][j - 1];
    }
    if (tight && A[k - 1][j] < vmax) vmax = A[k - 1][j];
    for (int v = vmax; v >= 0; v--) {
        int hh = h + v * (v - 1);
        if (hh > H) continue;
        if (cs[j] + v > K || ch[j] + v * (v - 1) > H) continue;
        int ok = 1;
        for (int b = 0; b < j && ok; b++) if (A[k][b] && cip[b][j] + A[k][b] * v > L) ok = 0;
        if (!ok) continue;
        for (int r = 0; r < k; r++) { IPR[k][r] += A[r][j] * v; if (IPR[k][r] > L) ok = 0; }
        if (ok) {
            int rem = K - s - v;
            for (int r = 0; r < k && ok; r++) {
                int need = L - IPR[k][r];
                if (need == 0) continue;
                int mx = 0;
                for (int jj = j + 1; jj < NN; jj++) if (A[r][jj] > mx) mx = A[r][jj];
                if (need > rem * mx) ok = 0;
            }
            if (ok) {
                int hp = H - hh, R = NN - j - 1;
                if (rem == 0 && hp != 0) ok = 0;
                else if (R == 0 && (rem != 0 || hp != 0)) ok = 0;
                else if (R > 0) {
                    if (minh_spread(rem, R) > hp) ok = 0;
                    if (rem <= VMAX && rem * (rem - 1) < hp) ok = 0; /* max H for sum rem is rem(rem-1) */
                }
            }
            if (ok) {
                A[k][j] = v;
                row_rec(k, j + 1, s + v, hh, tight && (v == A[k - 1][j]));
                A[k][j] = 0;
            }
        }
        for (int r = 0; r < k; r++) IPR[k][r] -= A[r][j] * v;
    }
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: enumA NN K H L [maxdepth] [maxprint]\n"); return 1; }
    NN = atoi(argv[1]); K = atoi(argv[2]); H = atoi(argv[3]); L = atoi(argv[4]);
    maxdepth = argc > 5 ? atoi(argv[5]) : NN;
    if (argc > 6) maxprint = atoll(argv[6]);
    if (argc > 7) dump = atoi(argv[7]);
    VMAX = 0; while ((VMAX + 1) * VMAX <= H && VMAX + 1 <= K) VMAX++;
    memset(A, 0, sizeof A);
    search(0);
    for (int k = 0; k <= NN; k++) if (cnt[k]) printf("level %d nodes %lld\n", k, cnt[k]);
    printf("solutions %lld\n", nsol);
    return 0;
}
