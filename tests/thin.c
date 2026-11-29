// Referee (AI agent): thinned system H' (by definition) on a small instance; measures the quantities of (Q2)-(Q4)
// of Theorem STT (paper, section 1):
// degrees, codegrees, classDeg (item (h) and all sizes), commonDeg (item (i), all sizes).
// usage: thin N W D0 seed     (A empty, I = [1,2N], keep probability D0/W)
// Compile: cc -O2 -o thin thin.c -lm
// These sizes are outside the regime of items (h), (i): the program says nothing about their constants.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXV 200000
#define MC 1024
static int N, W, n, nc;
static int cls[MC], pA[MC], pB[MC];
static unsigned char good2[MC][MC], share[MC][MC];
static int stamp[2 * MAXV + 1], cur = 0;
static int sidon(const int *x, int m) { cur++;
  for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) { int d = abs(x[i] - x[j]); if (d == 0 || stamp[d] == cur) return 0; stamp[d] = cur; } return 1; }
static int sid3(int a, int b, int c) { int x[6] = {pA[a], pB[a], pA[b], pB[b], pA[c], pB[c]}; return sidon(x, 6); }
static int deg[5][MC], cd[MC][64], cd4[MC][64], cod2[MC][MC];
static void addconf(int *m, int j) {
  for (int i = 0; i < j; i++) { deg[j][m[i]]++;
    for (int l = 0; l < j; l++) if (l != i) { cd[m[i]][cls[m[l]]]++; if (j == 4) cd4[m[i]][cls[m[l]]]++; share[m[i]][m[l]] = 1; cod2[m[i]][m[l]]++; } } }
int main(int argc, char **argv) {
  N = atoi(argv[1]); W = atoi(argv[2]); double D0 = atof(argv[3]); srand48(atoi(argv[4])); n = 2 * N;
  for (int a = 0; a < n; a++) for (int z = 0; z < W; z++) if (drand48() < D0 / W) { cls[nc] = a; pA[nc] = z; pB[nc] = z + a + 1; nc++; if (nc >= MC) return 1; }
  long e2 = 0, e3 = 0, e4 = 0, sharedpt = 0;
  for (int a = 0; a < nc; a++) for (int b = a + 1; b < nc; b++) {
    if (pA[a] == pA[b] || pA[a] == pB[b] || pB[a] == pA[b] || pB[a] == pB[b]) sharedpt++;
    if (cls[a] == cls[b]) continue;
    int g = 1, xa[2] = {pA[a], pB[a]}, xb[2] = {pA[b], pB[b]};
    for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) if (abs(xa[i] - xb[j]) <= 2 * N) g = 0;
    int x[4] = {pA[a], pB[a], pA[b], pB[b]}; g = g && sidon(x, 4);
    good2[a][b] = good2[b][a] = g; if (!g) { int m[2] = {a, b}; addconf(m, 2); e2++; } }
  for (int a = 0; a < nc; a++) for (int b = a + 1; b < nc; b++) { if (!good2[a][b]) continue;
    for (int c = b + 1; c < nc; c++) { if (!good2[a][c] || !good2[b][c]) continue;
      if (!sid3(a, b, c)) { int m[3] = {a, b, c}; addconf(m, 3); e3++; continue; }
      for (int d = c + 1; d < nc; d++) { if (!good2[a][d] || !good2[b][d] || !good2[c][d]) continue;
        int x[8] = {pA[a], pB[a], pA[b], pB[b], pA[c], pB[c], pA[d], pB[d]};
        if (sidon(x, 8)) continue;
        if (!sid3(a, b, d) || !sid3(a, c, d) || !sid3(b, c, d)) continue;
        int m[4] = {a, b, c, d}; addconf(m, 4); e4++; } } }
  int D2 = 0, D3 = 0, D4 = 0, CD = 0, CD4 = 0, C2 = 0, CM = 0, minl = 1 << 30; int cnt[64] = {0};
  for (int a = 0; a < nc; a++) { cnt[cls[a]]++; if (deg[2][a] > D2) D2 = deg[2][a]; if (deg[3][a] > D3) D3 = deg[3][a]; if (deg[4][a] > D4) D4 = deg[4][a];
    for (int f = 0; f < n; f++) { if (cd[a][f] > CD) CD = cd[a][f]; if (cd4[a][f] > CD4) CD4 = cd4[a][f]; }
    for (int b = 0; b < nc; b++) if (b != a) { if (cod2[a][b] > C2) C2 = cod2[a][b];
      int s = 0; for (int x = 0; x < nc; x++) if (x != a && x != b && share[a][x] && share[b][x]) s++; if (s > CM) CM = s; } }
  for (int f = 0; f < n; f++) if (cnt[f] < minl) minl = cnt[f];
  printf("N=%d n=%d W=%d D0=%.0f kept=%d (min class %d) pairs with a common point=%ld | H': %ld pairs %ld triples %ld quads | max deg2=%d deg3=%d deg4=%d | max codeg(pair)=%d  max classDeg=%d (quads only: %d)  max commonDeg=%d\n",
         N, n, W, D0, nc, minl, sharedpt, e2, e3, e4, D2, D3, D4, C2, CD, CD4, CM);
  return 0; }
