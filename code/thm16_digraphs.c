/* thm16_digraphs.c -- the cases y = 5, 6, 7 of Lemma 5.12 (paper, Section 5.3), checked by enumeration.

   Setting: n = (m+2)^2 + 3, lam = 2m+6, at least one X index, y = number of Y indices.
   D = the oriented graph of the arrows between Y indices (no 2-cycles, Lemma 5.3(c)).
   For a vertex w of D: beta_w, gamma_w = out- and in-degree, f_w = y-1-beta_w-gamma_w,
   F = sum f_w, S+_w = sum of gamma over the out-neighbours of w, S-_w = sum of beta over the
   in-neighbours.  For each D the three conditions of the proof are linear in m:
     (L)   2P_w  = (2-f_w) m + 3(3-y) - 3 beta_w + gamma_w + 2 S+_w >= 0   for every w,
           2P'_w = (2-f_w) m + 3(3-y) - 3 gamma_w + beta_w + 2 S-_w >= 0  for every w;
     (N)   4n_2 = m(16-4y+F) + 5y^2-21y+28-2F - 2 sum gamma^2 >= 0, and the same with beta;
     (Pi)  m(8-F) + sum(beta^2+gamma^2) <= 3y^2-y-14.
   The program enumerates all oriented graphs on y vertices whose out-degrees are non-increasing in
   the order of the vertices (every oriented graph is isomorphic to one of them, and the conditions
   do not depend on the labels), and for each computes the set of integers m >= mlo satisfying the
   selected conditions (an interval, no upper limit).  A "survivor" is a graph for which this set
   is non-empty.  With sym = 0 every labelled oriented graph is enumerated (3^C(y,2) of them).

   usage: thm16_digraphs y mask mlo sym
          mask: 1 = (L), 2 = (N), 4 = (Pi); 7 = all three
   Expected (paper, Section 7, and code/README.md):
     mask 7, mlo 13, y = 1..7: 0 survivors (Lemma 5.12; y <= 4 are also covered by Lemma 5.11);
     mask 5 (L)+(Pi), y = 5: 0;  mask 3 (L)+(N), y = 6, 7: 0  -- the conditions used in the proof;
     controls: mask 3, y = 5 and mask 5, y = 6 have survivors (the other condition is needed),
               mask 7, mlo 1 has survivors for every y = 3..7 (the bound m >= 13 is needed).
   Plain C99; seconds, except y = 7 (about a minute). */
#include <stdio.h>
#include <stdlib.h>
#ifdef _WIN32
#include <windows.h>
#endif

#define MAXY 8
static int Y, MASK, SYM;
static long long MLO;
static int adj[MAXY][MAXY]; /* adj[i][j] = 1 if i -> j */
static int bo[MAXY], gi[MAXY];
static long long leaves, surv;
static int printed;
static const long long INF = 1LL << 40;

/* intersect [lo, hi] with { m : A m + C >= 0 } */
static void addc(long long A, long long C, long long *lo, long long *hi) {
  if (A > 0) {
    long long num = -C, t = num / A;
    if (num % A != 0 && num > 0) t++;
    if (t > *lo) *lo = t;
  } else if (A < 0) {
    long long a = -A, q;
    if (C >= 0) q = C / a; else q = -((-C + a - 1) / a);
    if (q < *hi) *hi = q;
  } else if (C < 0) {
    *lo = INF + 1; /* empty */
  }
}

static void leaf(void) {
  int y = Y, F = 0, f[MAXY], Sp[MAXY], Sm[MAXY];
  long long sg2 = 0, sb2 = 0, lo = MLO, hi = INF;
  leaves++;
  for (int i = 0; i < y; i++) {
    f[i] = y - 1 - bo[i] - gi[i]; F += f[i];
    sg2 += gi[i] * gi[i]; sb2 += bo[i] * bo[i];
  }
  for (int i = 0; i < y; i++) {
    Sp[i] = 0; Sm[i] = 0;
    for (int j = 0; j < y; j++) {
      if (adj[i][j]) Sp[i] += gi[j];
      if (adj[j][i]) Sm[i] += bo[j];
    }
  }
  if (MASK & 1)
    for (int i = 0; i < y; i++) {
      addc(2 - f[i], 3 * (3 - y) - 3 * bo[i] + gi[i] + 2 * Sp[i], &lo, &hi);
      addc(2 - f[i], 3 * (3 - y) - 3 * gi[i] + bo[i] + 2 * Sm[i], &lo, &hi);
    }
  if (MASK & 2) {
    addc(16 - 4 * y + F, 5 * y * y - 21 * y + 28 - 2 * F - 2 * sg2, &lo, &hi);
    addc(16 - 4 * y + F, 5 * y * y - 21 * y + 28 - 2 * F - 2 * sb2, &lo, &hi);
  }
  if (MASK & 4) addc(-(8 - F), 3 * y * y - y - 14 - sg2 - sb2, &lo, &hi);
  if (lo <= hi) {
    surv++;
    if (printed < 2) {
      printed++;
      if (hi >= INF) printf("  survivor: m >= %lld, F=%d, arrows:", lo, F);
      else printf("  survivor: %lld <= m <= %lld, F=%d, arrows:", lo, hi, F);
      for (int i = 0; i < y; i++) {
        printf(" %d->{", i);
        for (int j = 0; j < y; j++) if (adj[i][j]) printf("%d", j);
        printf("}");
      }
      printf("\n");
    }
  }
}

/* decide the pairs (i, j), j > i, one by one: no arrow, i -> j, or j -> i */
static void rec(int i, int j) {
  if (i == Y - 1) { /* all pairs decided */
    if (SYM && i > 0 && bo[i] > bo[i - 1]) return;
    leaf();
    return;
  }
  if (j == Y) { /* the out-degree of i is final */
    if (SYM && i > 0 && bo[i] > bo[i - 1]) return;
    rec(i + 1, i + 2);
    return;
  }
  rec(i, j + 1);
  adj[i][j] = 1; bo[i]++; gi[j]++; rec(i, j + 1); adj[i][j] = 0; bo[i]--; gi[j]--;
  adj[j][i] = 1; bo[j]++; gi[i]++; rec(i, j + 1); adj[j][i] = 0; bo[j]--; gi[i]--;
}

int main(int argc, char **argv) {
  if (argc < 5) {
    fprintf(stderr, "usage: thm16_digraphs y mask mlo sym   (mask: 1=(L) 2=(N) 4=(Pi))\n");
    return 1;
  }
#ifdef _WIN32
  SetPriorityClass(GetCurrentProcess(), IDLE_PRIORITY_CLASS);
#endif
  Y = atoi(argv[1]); MASK = atoi(argv[2]); MLO = atoll(argv[3]); SYM = atoi(argv[4]);
  if (Y < 1 || Y > MAXY) { fprintf(stderr, "1 <= y <= %d\n", MAXY); return 1; }
  printf("y=%d conditions=%s%s%s m>=%lld %s\n", Y, MASK & 1 ? "(L)" : "", MASK & 2 ? "(N)" : "",
         MASK & 4 ? "(Pi)" : "", MLO, SYM ? "out-degrees non-increasing" : "all labelled graphs");
  if (Y == 1) leaf(); else rec(0, 1);
  printf("graphs=%lld survivors=%lld\n", leaves, surv);
  return 0;
}
