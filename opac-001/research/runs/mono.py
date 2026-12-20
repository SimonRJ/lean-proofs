exec(open('/tmp/psi/psi.py').read().split("m = int(sys.argv[1])")[0])
bad = []
for n in range(1, 81):
    N = rank_counts_fast(n)
    for s in range(0, n):
        if N.get(s, 0) < N.get(s + 1, 0): bad.append((n, s, N.get(s, 0), N.get(s + 1, 0)))
from collections import Counter
print('violations of N(s,n) >= N(s+1,n), 0<=s, n<=80, grouped by n-s:', Counter(n - s for n, s, a, b in bad))
print([b for b in bad if b[0] - b[1] != 2][:10])
print('violations with n-s != 2, by n:', sorted(set(b[0] for b in bad if b[0] - b[1] != 2)))
print('all (n,s) with n>=20, n-s!=2:', [(b[0], b[1]) for b in bad if b[0] >= 20 and b[0] - b[1] != 2])
