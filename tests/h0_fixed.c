// Referee check of Lemma 3 of the paper in the SPARSE regime: exact degrees of single candidates c0 in the FULL H0.
// Numbering: this program was written against an earlier write-up of the argument. Its "Lemma 2" is
// Lemma 3 of paper/erdos1194_upper_bound.md (structure and counts of H0).
// Input: N P k a_1..a_k nI i_1..i_nI  nsamples seed
// For each sampled c0: enumerate all pairs and triples of other candidates (distinct classes), by definition.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXP 70000
static int N, P, W, k, A[512], nI, I[512], nc;
static char phi[2 * MAXP + 1], inDA[2 * MAXP + 1];
static int *cls, *pA, *pB;
static int stamp[MAXP], cur = 0;
static inline int sidon(const int *x, int m) {
  cur++;
  for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) {
    int d = x[i] > x[j] ? x[i] - x[j] : x[j] - x[i];
    if (d == 0 || stamp[d] == cur) return 0;
    stamp[d] = cur;
  }
  return 1;
}
static inline int goodpair(int a, int b) {  // by definition: (g1) and (g2)
  if (phi[pA[a] - pA[b] + MAXP] || phi[pA[a] - pB[b] + MAXP] || phi[pB[a] - pA[b] + MAXP] || phi[pB[a] - pB[b] + MAXP]) return 0;
  int x[4] = {pA[a], pB[a], pA[b], pB[b]};
  return sidon(x, 4);
}
int main(void) {
  int ns, seed;
  scanf("%d %d %d", &N, &P, &k); for (int i = 0; i < k; i++) scanf("%d", &A[i]);
  scanf("%d", &nI); for (int i = 0; i < nI; i++) scanf("%d", &I[i]);
  scanf("%d %d", &ns, &seed); srand48(seed);
  W = P - 2 * N;
  for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) if (i != j) inDA[A[i] - A[j] + MAXP] = 1;
  int sizePhi = 0;
  for (int x = -MAXP; x <= MAXP; x++) { phi[x + MAXP] = inDA[x + MAXP] || (x >= -2 * N && x <= 2 * N); sizePhi += phi[x + MAXP]; }
  int n = nI; nc = n * W;
  cls = malloc(nc * 4); pA = malloc(nc * 4); pB = malloc(nc * 4);
  for (int a = 0; a < n; a++) for (int z = 0; z < W; z++) { int c = a * W + z; cls[c] = a; pA[c] = z; pB[c] = z + I[a]; }
  printf("N=%d P=%d W=%d |A|=%d n=%d |Omega|=%d |Phi0|=%d\n", N, P, W, k, n, nc, sizePhi);
  printf("bounds: Delta2 <= %ld, Delta3 <= %ld, Delta_{3,2} <= %d, Delta4 <= %ld, Delta_{4,2} <= %ld, Delta_{4,3} <= %d\n",
         4L * n * sizePhi, 1296L * n * n * W, 1296 * n, 8L * n * n * n * W * W, 4096L * n * n * W, 4096 * n);
  int *g = malloc(nc * 4); uint32_t *c3 = malloc(nc * 4), *c4 = malloc(nc * 4);
  uint32_t *c43 = NULL;
  for (int s = 0; s < ns; s++) {
    int c0 = (int)(drand48() * nc), ng = 0; long d2 = 0, d3 = 0, d4 = 0;
    memset(c3, 0, nc * 4); memset(c4, 0, nc * 4);
    for (int b = 0; b < nc; b++) { if (cls[b] == cls[c0]) continue; if (goodpair(c0, b)) g[ng++] = b; else d2++; }
    c43 = realloc(c43, (size_t)ng * ng * sizeof(uint32_t)); memset(c43, 0, (size_t)ng * ng * sizeof(uint32_t));
    // pairwise goodness among the good neighbours
    unsigned char *gg = malloc((size_t)ng * ng);
    for (int i = 0; i < ng; i++) for (int j = i + 1; j < ng; j++) gg[(size_t)i * ng + j] = (cls[g[i]] != cls[g[j]]) && goodpair(g[i], g[j]);
    // triple goodness with c0: t3[i][j] = 1 iff {c0, g_i, g_j} pairwise good and its 6 points are Sidon
    unsigned char *t3 = calloc((size_t)ng * ng, 1);
    for (int i = 0; i < ng; i++) for (int j = i + 1; j < ng; j++) {
      if (!gg[(size_t)i * ng + j]) continue;
      int x[6] = {pA[c0], pB[c0], pA[g[i]], pB[g[i]], pA[g[j]], pB[g[j]]};
      if (sidon(x, 6)) t3[(size_t)i * ng + j] = 1; else { d3++; c3[g[i]]++; c3[g[j]]++; }
    }
    for (int i = 0; i < ng; i++) for (int j = i + 1; j < ng; j++) {
      if (!t3[(size_t)i * ng + j]) continue;
      for (int l = j + 1; l < ng; l++) {
        if (!t3[(size_t)i * ng + l] || !t3[(size_t)j * ng + l]) continue;
        // all three triples with c0 are good; the triple {g_i,g_j,g_l} must be good too
        int y[6] = {pA[g[i]], pB[g[i]], pA[g[j]], pB[g[j]], pA[g[l]], pB[g[l]]};
        int x[8] = {pA[c0], pB[c0], y[0], y[1], y[2], y[3], y[4], y[5]};
        if (sidon(x, 8)) continue;
        if (!sidon(y, 6)) continue;
        d4++; c4[g[i]]++; c4[g[j]]++; c4[g[l]]++;
        c43[(size_t)i * ng + j]++; c43[(size_t)i * ng + l]++; c43[(size_t)j * ng + l]++;
      }
    }
    uint32_t m3 = 0, m42 = 0, m43 = 0;
    for (int b = 0; b < nc; b++) { if (c3[b] > m3) m3 = c3[b]; if (c4[b] > m42) m42 = c4[b]; }
    for (size_t i = 0; i < (size_t)ng * ng; i++) if (c43[i] > m43) m43 = c43[i];
    printf("c0=(d=%d,z=%d): deg2=%ld deg3=%ld deg4=%ld  max_{c'} #3-edges{c0,c'}=%u  #4-edges{c0,c'}=%u  #4-edges{c0,c',c''}=%u   deg4/(8n^3W^2)=%.4f\n",
           I[cls[c0]], pA[c0], d2, d3, d4, m3, m42, m43, (double)d4 / (8.0 * n * n * n * W * W));
    fflush(stdout);
    free(gg); free(t3);
  }
  return 0;
}
