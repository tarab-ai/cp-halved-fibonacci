/* Independent check of the element-cut first-return certificate.
   Search for a D-free set S in [0,Y] with 0 in S such that
     (i)  P*|S ∩ [0,x)| - C*x >= 1 for every x in S, x > 0, and
     (ii) P*|S| - C*(Y+1) >= 1.
   Exhaustive depth-first search over sets satisfying (i); reports the first set that
   also satisfies (ii), or NONE.  Written from the statement of the lemma.
   usage: cert C P Y d1 d2 ...      */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXY 4096
static int D[64], nd, Y; static long long C, P;
static int blocked[MAXY + 2048];
static int elems[MAXY + 2];
static unsigned long long nodes = 0;

static int dfs(int cnt, int last) {
    nodes++;
    if (P * cnt - C * (long long)(Y + 1) >= 1) return 1;          /* (ii) holds: counterexample */
    long long xmax = (P * cnt - 1) / C;                            /* (i): P*cnt - C*x >= 1 */
    if (xmax > Y) xmax = Y;
    for (int x = last + 1; x <= xmax; x++) {
        if (blocked[x]) continue;
        for (int i = 0; i < nd; i++) blocked[x + D[i]]++;
        elems[cnt] = x;
        int r = dfs(cnt + 1, x);
        for (int i = 0; i < nd; i++) blocked[x + D[i]]--;
        if (r) return 1;
    }
    return 0;
}
int main(int argc, char **argv) {
    C = atoll(argv[1]); P = atoll(argv[2]); Y = atoi(argv[3]);
    nd = 0;
    for (int i = 4; i < argc; i++) { int d = atoi(argv[i]); if (d <= Y) D[nd++] = d; }
    memset(blocked, 0, sizeof blocked);
    for (int i = 0; i < nd; i++) blocked[D[i]]++;
    elems[0] = 0;
    int r = dfs(1, 0);
    printf("C/P=%lld/%lld Y=%d D=", C, P, Y);
    for (int i = 0; i < nd; i++) printf("%d%s", D[i], i + 1 < nd ? "," : "");
    if (r) {
        int cnt = 0; while (cnt < MAXY && (cnt == 0 || elems[cnt] > elems[cnt-1])) cnt++;
        printf("  COUNTEREXAMPLE after %llu nodes\n", nodes);
    } else printf("  NONE (certificate holds), nodes=%llu\n", nodes);
    return 0;
}
