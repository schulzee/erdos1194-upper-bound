// Referee brute force for the paper, section 5: Lemma C and the count behind item (h) of Lemma 4+.
// Written by an AI referee agent. Nothing here is a proof.
// H0 is computed FROM THE DEFINITION of section 3 of the paper (minimal bad sets); no lemma is used.
// Compile: cc -O2 -o lemc lemc.c
// usage: lemc N W nI i_1..i_nI  nA a_1..a_nA  nc1 seed
// Candidates (d,z), d in I, 0 <= z < W, points {z, z+d}.  Phi0 = D(A) u [-2N,2N].
// For nc1 candidates c1 (random): Q(c1) = {3-sets T : T u {c1} in H0}; for every c2:
// comm(c2) = #{T in Q(c1) : T u {c2} in H0}.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXV 20000
static int N, W, n, I[64], nA, A[256], nc;
static char phi[2 * MAXV + 1];
static int cls[8192], pA[8192], pB[8192];
static unsigned char *good2;
static int stamp[2 * MAXV + 1], cur = 0;
static int sidon(const int *x, int m) {
  cur++;
  for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) {
    int d = x[i] > x[j] ? x[i] - x[j] : x[j] - x[i];
    if (d == 0 || stamp[d] == cur) return 0;
    stamp[d] = cur;
  }
  return 1;
}
static int g1pair(int a, int b) {
  int xa[2] = {pA[a], pB[a]}, xb[2] = {pA[b], pB[b]};
  for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) if (phi[xa[i] - xb[j] + MAXV]) return 0;
  return 1;
}
static int sid3(int a, int b, int c) { int x[6] = {pA[a], pB[a], pA[b], pB[b], pA[c], pB[c]}; return sidon(x, 6); }
static int G(int a, int b) { return good2[(size_t)a * nc + b]; }
// is {a,b,c,d} a minimal bad set (an element of H0 of size 4)?  by definition
static int inH0_4(int a, int b, int c, int d) {
  if (cls[a] == cls[b] || cls[a] == cls[c] || cls[a] == cls[d] || cls[b] == cls[c] || cls[b] == cls[d] || cls[c] == cls[d]) return 0;
  if (!G(a, b) || !G(a, c) || !G(a, d) || !G(b, c) || !G(b, d) || !G(c, d)) return 0;
  int x[8] = {pA[a], pB[a], pA[b], pB[b], pA[c], pB[c], pA[d], pB[d]};
  if (sidon(x, 8)) return 0;
  return sid3(a, b, c) && sid3(a, b, d) && sid3(a, c, d) && sid3(b, c, d);
}
typedef struct { int t[3]; } Tr;
int main(int argc, char **argv) {
  int k = 1; N = atoi(argv[k++]); W = atoi(argv[k++]); n = atoi(argv[k++]);
  for (int i = 0; i < n; i++) I[i] = atoi(argv[k++]);
  nA = atoi(argv[k++]); for (int i = 0; i < nA; i++) A[i] = atoi(argv[k++]);
  int nc1 = atoi(argv[k++]); int seed = atoi(argv[k++]); srand48(seed);
  for (int x = -2 * N; x <= 2 * N; x++) phi[x + MAXV] = 1;
  for (int i = 0; i < nA; i++) for (int j = 0; j < nA; j++) if (i != j) phi[A[i] - A[j] + MAXV] = 1;
  nc = 0; for (int a = 0; a < n; a++) for (int z = 0; z < W; z++) { cls[nc] = a; pA[nc] = z; pB[nc] = z + I[a]; nc++; }
  good2 = calloc((size_t)nc * nc, 1); long nbad2 = 0, npair = 0;
  for (int a = 0; a < nc; a++) for (int b = 0; b < nc; b++) if (cls[a] != cls[b]) {
    int x[4] = {pA[a], pB[a], pA[b], pB[b]};
    int g = g1pair(a, b) && sidon(x, 4); good2[(size_t)a * nc + b] = g; if (a < b) { npair++; nbad2 += !g; }
  }
  double n2W2 = (double)n * n * W * W, n3W = (double)n * n * n * W, n3W2 = (double)n * n * n * W * W;
  printf("N=%d W=%d n=%d |A|=%d |Omega|=%d  bad pairs: %.3f of all pairs of distinct classes\n", N, W, n, nA, nc, (double)nbad2 / npair);
  Tr *Q = malloc(sizeof(Tr) * 40000000L); long *comm = malloc(sizeof(long) * nc);
  for (int it = 0; it < nc1; it++) {
    int c1 = (int)(drand48() * nc); long nq = 0; long cd[64] = {0};
    for (int a = 0; a < nc; a++) { if (cls[a] == cls[c1] || !G(c1, a)) continue;
      for (int b = a + 1; b < nc; b++) { if (cls[b] == cls[a] || cls[b] == cls[c1] || !G(c1, b) || !G(a, b)) continue;
        if (!sid3(c1, a, b)) continue;
        for (int c = b + 1; c < nc; c++) { if (cls[c] == cls[b]) continue;
          if (inH0_4(c1, a, b, c)) { Q[nq].t[0] = a; Q[nq].t[1] = b; Q[nq].t[2] = c; nq++; cd[cls[a]]++; cd[cls[b]]++; cd[cls[c]]++; if (nq >= 40000000L) { printf("Q overflow\n"); return 1; } } } } }
    long cdmax = 0; for (int f = 0; f < n; f++) if (cd[f] > cdmax) cdmax = cd[f];
    memset(comm, 0, sizeof(long) * nc);
    for (long q = 0; q < nq; q++) { int a = Q[q].t[0], b = Q[q].t[1], c = Q[q].t[2];
      for (int c2 = 0; c2 < nc; c2++) { if (c2 == c1) continue; if (inH0_4(c2, a, b, c)) comm[c2]++; } }
    long mD = 0, mS = 0; int aD = -1, aS = -1;
    for (int c2 = 0; c2 < nc; c2++) { if (c2 == c1) continue;
      int share = (pA[c1] == pA[c2] || pA[c1] == pB[c2] || pB[c1] == pA[c2] || pB[c1] == pB[c2]);
      if (share) { if (comm[c2] > mS) { mS = comm[c2]; aS = c2; } } else if (comm[c2] > mD) { mD = comm[c2]; aD = c2; } }
    printf("c1=(%d,%d): deg4=%ld (=%.4f n^3W^2; bound 8)  max classDeg4=%ld (=%.4f n^2W^2; bound 4096)\n", I[cls[c1]], pA[c1], nq, nq / n3W2, cdmax, cdmax / n2W2);
    printf("   Lemma C: max common triples, point-disjoint c2: %ld at c2=(%d,%d)  = %.4f*(n^3W+n^2W^2) (bound 9216) = %.4f*deg4\n",
           mD, aD >= 0 ? I[cls[aD]] : 0, aD >= 0 ? pA[aD] : 0, mD / (n3W + n2W2), nq ? (double)mD / nq : 0.0);
    printf("   c2 with a common point (outside Lemma C): max %ld at c2=(%d,%d) = %.4f*deg4\n", mS, aS >= 0 ? I[cls[aS]] : 0, aS >= 0 ? pA[aS] : 0, nq ? (double)mS / nq : 0.0);
    fflush(stdout);
  }
  return 0;
}
