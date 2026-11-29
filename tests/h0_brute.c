// Referee check of Lemma 3 of the paper: brute force of the conflict hypergraph H0 BY DEFINITION.
// Numbering: this program was written against an earlier write-up of the argument. Its "Lemma 2" is
// Lemma 3 of paper/erdos1194_upper_bound.md (structure and counts of H0).
// Input (stdin): N P k a_1..a_k  nI  i_1..i_nI   (nI = 0: take I = [1,2N] \ D(A))   check5(0/1)
// Candidates: (d,z), d in I, z in [0,W), W = P-2N, points {z, z+d}.
// A set S of candidates of pairwise distinct classes is good iff
//   (g1) no cross difference (points of different members) lies in Phi0 = D(A) u [-2N,2N]
//   (g2) the point set is a Sidon set (all positive pairwise differences distinct).
// H0 = minimal bad sets.  Everything is recomputed from the definition; no formula of the paper is used
// except to print the bounds next to the measured maxima.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXP 70000
static int N, P, W, k, A[256], nI, I[256], nc;
static char phi[2 * MAXP + 1];            // phi[x+MAXP] = 1 iff x in Phi0
static int cls[8192], pos[8192], pA[8192], pB[8192];
static int stamp[MAXP], cur = 0;
static int sidon(const int *x, int m) {    // by definition
  cur++;
  for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) {
    int d = x[i] > x[j] ? x[i] - x[j] : x[j] - x[i];
    if (d == 0) return 0;
    if (stamp[d] == cur) return 0;
    stamp[d] = cur;
  }
  return 1;
}
static int g1pair(int a, int b) {          // 1 iff (g1) holds for the pair
  int xa[2] = {pA[a], pB[a]}, xb[2] = {pA[b], pB[b]};
  for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) if (phi[xa[i] - xb[j] + MAXP]) return 0;
  return 1;
}
static unsigned char *good2;               // nc*nc
static uint32_t *cod3, *cod4;              // pair codegrees
static uint64_t *deg2, *deg3, *deg4;
// hash for triple codegree of 4-edges
static uint64_t *hk; static uint32_t *hv; static uint64_t hsize;
static void hinc(uint64_t key) {
  uint64_t h = (key * 0x9E3779B97F4A7C15ULL) & (hsize - 1);
  while (hk[h] != ~0ULL && hk[h] != key) h = (h + 1) & (hsize - 1);
  hk[h] = key; hv[h]++;
}
int main(void) {
  int check5;
  if (scanf("%d %d %d", &N, &P, &k) != 3) return 1;
  for (int i = 0; i < k; i++) scanf("%d", &A[i]);
  scanf("%d", &nI);
  int givenI[256]; for (int i = 0; i < nI; i++) scanf("%d", &givenI[i]);
  scanf("%d", &check5);
  double q = 1.0; int seed = 1; if (scanf("%lf %d", &q, &seed) < 2) { q = 1.0; seed = 1; }
  srand48(seed);
  W = P - 2 * N;
  static char inDA[2 * MAXP + 1];
  for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) if (i != j) inDA[A[i] - A[j] + MAXP] = 1;
  int sizePhi = 0;
  for (int x = -MAXP; x <= MAXP; x++) { phi[x + MAXP] = inDA[x + MAXP] || (x >= -2 * N && x <= 2 * N); sizePhi += phi[x + MAXP]; }
  if (nI == 0) { for (int d = 1; d <= 2 * N; d++) if (!inDA[d + MAXP]) I[nI++] = d; }
  else { for (int i = 0; i < nI; i++) { if (inDA[givenI[i] + MAXP]) { printf("I meets D(A)\n"); return 1; } I[i] = givenI[i]; } }
  int n = nI; nc = 0;
  for (int a = 0; a < n; a++) for (int z = 0; z < W; z++) { if (q < 1.0 && drand48() >= q) continue; int c = nc++; cls[c] = a; pos[c] = z; pA[c] = z; pB[c] = z + I[a]; }
  if (q < 1.0) printf("SUBSAMPLE of the candidates, keep probability %.4f: measured values are for the induced subhypergraph\n", q);
  // K0 and r_A
  long K0 = 0, rmax = 0;
  for (int u = 1; u <= 2 * MAXP; u++) {
    long s = 0, r = 0;
    for (int x = -MAXP; x + u <= MAXP; x++) { if (phi[x + MAXP] && phi[x + u + MAXP]) s++; if (inDA[x + MAXP] && inDA[x + u + MAXP]) r++; }
    if (s > K0) K0 = s; if (r > rmax) rmax = r;
  }
  printf("N=%d P=%d W=%d |A|=%d n=%d |Omega|=%d |Phi0|=%d K0=%ld max r_A=%ld (bound K0 <= r+8N+2 = %ld)\n", N, P, W, k, n, nc, sizePhi, K0, rmax, rmax + 8 * N + 2);
  good2 = calloc((size_t)nc * nc, 1); cod3 = calloc((size_t)nc * nc, 4); cod4 = calloc((size_t)nc * nc, 4);
  deg2 = calloc(nc, 8); deg3 = calloc(nc, 8); deg4 = calloc(nc, 8);
  int words = (nc + 63) / 64; uint64_t *adj = calloc((size_t)nc * words, 8);
  long viol2b = 0, e2 = 0; long maxlocal = 0;
  int *local = calloc((size_t)nc * n, sizeof(int));
  for (int a = 0; a < nc; a++) for (int b = a + 1; b < nc; b++) {
    if (cls[a] == cls[b]) continue;
    int x[4] = {pA[a], pB[a], pA[b], pB[b]};
    int g1 = g1pair(a, b), sd = sidon(x, 4);
    if (g1 && !sd) viol2b++;                       // Lemma 2(b) says: never
    if (g1 && sd) { good2[(size_t)a * nc + b] = good2[(size_t)b * nc + a] = 1; }
    else { e2++; deg2[a]++; deg2[b]++; adj[(size_t)a * words + b / 64] |= 1ULL << (b % 64); adj[(size_t)b * words + a / 64] |= 1ULL << (a % 64);
           local[(size_t)a * n + cls[b]]++; local[(size_t)b * n + cls[a]]++; }
  }
  for (size_t i = 0; i < (size_t)nc * n; i++) if (local[i] > maxlocal) maxlocal = local[i];
  uint64_t D2 = 0; for (int c = 0; c < nc; c++) if (deg2[c] > D2) D2 = deg2[c];
  printf("2-edges: %ld  Delta2=%llu (bound 4n|Phi0| = %ld)  max nbrs in one class=%ld (bound 4|Phi0| = %d)  pairs with (g1) but not Sidon: %ld\n",
         e2, (unsigned long long)D2, 4L * n * sizePhi, maxlocal, 4 * sizePhi, viol2b);
  // common neighbours
  long cnDisj = 0, cnShare = 0;
  for (int a = 0; a < nc; a++) for (int b = a + 1; b < nc; b++) {
    int share = (pA[a] == pA[b] || pA[a] == pB[b] || pB[a] == pA[b] || pB[a] == pB[b]);
    long s = 0; for (int w = 0; w < words; w++) s += __builtin_popcountll(adj[(size_t)a * words + w] & adj[(size_t)b * words + w]);
    if (share) { if (s > cnShare) cnShare = s; } else if (s > cnDisj) cnDisj = s;
  }
  printf("common 2-degree: point-disjoint pairs max=%ld (bound 16nK0+4|Phi0| = %ld); pairs with a common point max=%ld\n", cnDisj, 16L * n * K0 + 4L * sizePhi, cnShare);
  // 3-edges and 4-edges
  hsize = 1ULL << 26; hk = malloc(hsize * 8); hv = calloc(hsize, 4); memset(hk, 0xFF, hsize * 8);
  long e3 = 0, e4 = 0, e5 = 0, good4 = 0;
  for (int a = 0; a < nc; a++) for (int b = a + 1; b < nc; b++) {
    if (!good2[(size_t)a * nc + b]) continue;
    for (int c = b + 1; c < nc; c++) {
      if (!good2[(size_t)a * nc + c] || !good2[(size_t)b * nc + c]) continue;
      int x[10] = {pA[a], pB[a], pA[b], pB[b], pA[c], pB[c]};
      if (!sidon(x, 6)) { e3++; deg3[a]++; deg3[b]++; deg3[c]++;
        cod3[(size_t)a * nc + b]++; cod3[(size_t)a * nc + c]++; cod3[(size_t)b * nc + c]++; continue; }
      for (int d = c + 1; d < nc; d++) {
        if (!good2[(size_t)a * nc + d] || !good2[(size_t)b * nc + d] || !good2[(size_t)c * nc + d]) continue;
        x[6] = pA[d]; x[7] = pB[d];
        if (sidon(x, 8)) {
          good4++;
          if (check5) for (int e = d + 1; e < nc; e++) {
            if (!good2[(size_t)a * nc + e] || !good2[(size_t)b * nc + e] || !good2[(size_t)c * nc + e] || !good2[(size_t)d * nc + e]) continue;
            x[8] = pA[e]; x[9] = pB[e];
            if (sidon(x, 10)) continue;
            // bad 5-set; minimal iff all five 4-subsets good
            int ids[5] = {a, b, c, d, e}, allgood = 1;
            for (int om = 0; om < 5 && allgood; om++) { int y[8], m = 0; for (int t = 0; t < 5; t++) if (t != om) { y[m++] = pA[ids[t]]; y[m++] = pB[ids[t]]; } if (!sidon(y, 8)) allgood = 0; }
            if (allgood) e5++;
          }
          continue;
        }
        // bad 4-set with (a,b,c) good; minimal iff the other three triples are Sidon
        int y1[6] = {pA[a], pB[a], pA[b], pB[b], pA[d], pB[d]}, y2[6] = {pA[a], pB[a], pA[c], pB[c], pA[d], pB[d]}, y3[6] = {pA[b], pB[b], pA[c], pB[c], pA[d], pB[d]};
        if (!sidon(y1, 6) || !sidon(y2, 6) || !sidon(y3, 6)) continue;
        e4++; deg4[a]++; deg4[b]++; deg4[c]++; deg4[d]++;
        int ids[4] = {a, b, c, d};
        for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) cod4[(size_t)ids[i] * nc + ids[j]]++;
        for (int om = 0; om < 4; om++) { uint64_t key = 0; for (int t = 0; t < 4; t++) if (t != om) key = key * 8192 + ids[t]; hinc(key); }
      }
    }
  }
  uint64_t D3 = 0, D4 = 0; uint32_t C3 = 0, C42 = 0, C43 = 0;
  for (int c = 0; c < nc; c++) { if (deg3[c] > D3) D3 = deg3[c]; if (deg4[c] > D4) D4 = deg4[c]; }
  for (size_t i = 0; i < (size_t)nc * nc; i++) { if (cod3[i] > C3) C3 = cod3[i]; if (cod4[i] > C42) C42 = cod4[i]; }
  for (uint64_t h = 0; h < hsize; h++) if (hv[h] > C43) C43 = hv[h];
  printf("3-edges: %ld  Delta3=%llu (bound 1296 n^2 W = %ld)  Delta_{3,2}=%u (bound 1296 n = %d)\n", e3, (unsigned long long)D3, 1296L * n * n * W, C3, 1296 * n);
  printf("4-edges: %ld  Delta4=%llu (bound 8 n^3 W^2 = %ld)  Delta_{4,2}=%u (bound 4096 n^2 W = %ld)  Delta_{4,3}=%u (bound 4096 n = %d)\n",
         e4, (unsigned long long)D4, 8L * n * n * n * W * W, C42, 4096L * n * n * W, C43, 4096 * n);
  if (check5) printf("good 4-sets: %ld   minimal bad 5-sets: %ld (theory: 0)\n", good4, e5);
  int ok = viol2b == 0 && D2 <= (uint64_t)4 * n * sizePhi && maxlocal <= 4 * sizePhi && cnDisj <= 16L * n * K0 + 4L * sizePhi && K0 <= rmax + 8 * N + 2
        && D3 <= (uint64_t)1296 * n * n * W && C3 <= (uint32_t)1296 * n && D4 <= (uint64_t)8 * n * n * n * W * W && C42 <= 4096UL * n * n * W && C43 <= (uint32_t)4096 * n && e5 == 0;
  printf("ALL BOUNDS %s\n", ok ? "HOLD" : "VIOLATED");
  return 0;
}
