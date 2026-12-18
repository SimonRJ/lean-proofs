"""Hook decomposition: lambda <-> (mu, a, b), a = first row, b = first column,
mu = lambda with first row and column removed. For fixed mu, rank = 2a - h - 1 runs
over an arithmetic progression of step 2 and length L(mu) = n - |mu| - mu1 - len(mu).
Blocks of 5 consecutive terms are rank-equidistributed mod 5 and can be cycled by a
natural rule (a -> a+3 inside the block). Only the leftover L mod 5 terms per mu need
a cross-fibre bijection. Count the leftovers."""
import sys
sys.path.insert(0, '.')
from collections import Counter
from refine import partitions, rank

def leftovers(n, m=5, mode='low'):
    tot = 0; rk = Counter(); mus = Counter()
    for s in range(n):
        for mu in partitions(s):
            mu1 = mu[0] if mu else 0
            L = n - s - mu1 - len(mu)
            if L <= 0: continue
            rho = L % m
            if rho == 0: continue
            h = n - s
            amin = mu1 + 1
            ranks = [2 * (amin + i) - h - 1 for i in range(L)]
            if mode == 'low': keep = ranks[:rho]
            elif mode == 'high': keep = ranks[L - rho:]
            else:
                st = (L - rho) // 2; keep = ranks[st:st + rho]
            tot += rho; mus[rho] += 1
            for r in keep: rk[r % m] += 1
    return tot, [rk[a] for a in range(m)], dict(mus)

for m, ns in [(5, [4, 9, 14, 19, 24, 29, 34]), (7, [5, 12, 19, 26, 33])]:
    for n in ns:
        print(m, n, 'p(n) leftovers:', {md: leftovers(n, m, md)[0] for md in ['low', 'mid']},
              leftovers(n, m, 'mid')[1:])
