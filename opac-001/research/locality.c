/* Bottleneck locality test for OPAC-001 (memory-light version of bottleneck.py).
   For partitions of n, classes C_r = {rank = r mod m}. For each r, the least D such that a
   bijection C_r -> C_{r+1} exists moving every partition at most D cells
   (D = sum |lambda_i - mu_i| / 2). Hopcroft-Karp on the threshold graph.
   usage: ./locality m n [a b]  (with a b: bottleneck for a bijection class a <-> class b) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 64
static int n, m, np = 0, cap = 0;
static unsigned char (*P)[MAXN];
static int *len, *rk;
static void push(int *a, int k) {
  if (np == cap) { cap = cap ? 2 * cap : 1024; P = realloc(P, cap * sizeof *P); len = realloc(len, cap * sizeof(int)); rk = realloc(rk, cap * sizeof(int)); }
  memset(P[np], 0, MAXN); for (int i = 0; i < k; i++) P[np][i] = a[i];
  len[np] = k; rk[np] = a[0] - k; np++;
}
static int buf[MAXN];
static void gen(int rem, int maxp, int k) {
  if (rem == 0) { push(buf, k); return; }
  for (int j = (rem < maxp ? rem : maxp); j >= 1; j--) { buf[k] = j; gen(rem - j, j, k + 1); }
}
static int dist(int x, int y) { int s = 0; for (int i = 0; i < n; i++) { int d = P[x][i] - P[y][i]; s += d < 0 ? -d : d; } return s / 2; }
/* Hopcroft-Karp */
static int NL, NR, *adjS, *adj, *mL, *mR, *lev, *q;
static int bfs(void) { int h = 0, t = 0, found = 0;
  for (int u = 0; u < NL; u++) { if (mL[u] < 0) { lev[u] = 0; q[t++] = u; } else lev[u] = -1; }
  while (h < t) { int u = q[h++]; for (int e = adjS[u]; e < adjS[u + 1]; e++) { int v = adj[e], w = mR[v];
      if (w < 0) found = 1; else if (lev[w] < 0) { lev[w] = lev[u] + 1; q[t++] = w; } } }
  return found; }
static int dfs(int u) { for (int e = adjS[u]; e < adjS[u + 1]; e++) { int v = adj[e], w = mR[v];
    if (w < 0 || (lev[w] == lev[u] + 1 && dfs(w))) { mL[u] = v; mR[v] = u; return 1; } } lev[u] = -1; return 0; }
int main(int argc, char **argv) {
  m = atoi(argv[1]); n = atoi(argv[2]); gen(n, n, 0);
  int *cls[16], cs[16] = {0};
  for (int r = 0; r < m; r++) cls[r] = malloc(np * sizeof(int));
  for (int i = 0; i < np; i++) { int r = ((rk[i] % m) + m) % m; cls[r][cs[r]++] = i; }
  printf("m=%d n=%d p(n)=%d class sizes:", m, n, np); for (int r = 0; r < m; r++) printf(" %d", cs[r]); printf("\n");
  int sz = cs[0];
  unsigned char *D = malloc((size_t)sz * sz);
  adjS = malloc((sz + 1) * sizeof(int)); adj = malloc((size_t)sz * sz * sizeof(int));
  mL = malloc(sz * sizeof(int)); mR = malloc(sz * sizeof(int)); lev = malloc(sz * sizeof(int)); q = malloc(sz * sizeof(int));
  int pa = argc > 3 ? atoi(argv[3]) : -1, pb = argc > 4 ? atoi(argv[4]) : -1;
  printf(pa >= 0 ? "min max-move for class pair:" : "min max-move per transition r->r+1:");
  for (int r = 0; r < (pa >= 0 ? 1 : m); r++) {
    int *A = pa >= 0 ? cls[pa] : cls[r], *B = pa >= 0 ? cls[pb] : cls[(r + 1) % m]; NL = NR = sz;
    for (int i = 0; i < sz; i++) for (int j = 0; j < sz; j++) { int d = dist(A[i], B[j]); D[(size_t)i * sz + j] = d > 255 ? 255 : d; }
    int best = -1;
    for (int T = 1; T < 255 && best < 0; T++) {
      int e = 0; for (int i = 0; i < sz; i++) { adjS[i] = e; for (int j = 0; j < sz; j++) if (D[(size_t)i * sz + j] <= T) adj[e++] = j; } adjS[sz] = e;
      for (int i = 0; i < sz; i++) mL[i] = mR[i] = -1;
      int M = 0; while (bfs()) for (int u = 0; u < sz; u++) if (mL[u] < 0 && dfs(u)) M++;
      if (M == sz) best = T;
    }
    printf(" %d", best); fflush(stdout);
  }
  printf("\n"); return 0;
}
