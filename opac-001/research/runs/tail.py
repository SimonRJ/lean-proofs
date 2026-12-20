import sys
exec(open('/tmp/psi/psi.py').read().split("m = int(sys.argv[1])")[0])
# psi_k = sum_{j>=0} N(k+h+mj) - N(k+h+1+mj), h=(m-1)/2  (the run decomposition read from the top)
for m in (5, 7):
    h = (m - 1) // 2
    bad = []
    for n in range(1, 61):
        N = rank_counts_fast(n)
        for k in range(0, n + 1):
            v = sum(N.get(k + h + m * j, 0) - N.get(k + h + 1 + m * j, 0) for j in range(0, n // m + 2))
            if v < 0: bad.append((n, k, v))
    from collections import Counter
    rel = Counter((n % m, n - k) for n, k, v in bad)
    print('m=%d: %d negative (n,k) with k>=0 for n<=60; by (n mod m, n-k):' % (m, len(bad)), sorted(rel.items())[:30])
