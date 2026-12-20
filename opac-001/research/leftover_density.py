"""Exact number of leftovers of the Durfee block rule (low blocks), via generating functions:
a family (d, s) leaves prod_i r(s_i) partitions unmoved, r(s) = (s+1) mod m (0 if divisible).
L(n) = [q^n] sum_d q^{d^2} prod_{i<=d} sum_s r(s) q^{i s}.
Also the elementary bound  L(n) <= p(n)/(K+1) + p(n) - p(n - mK)  for every K >= 1."""
import sys

def series_leftovers(N, m=5):
    total = [0] * (N + 1)
    d = 1
    while d * d <= N:
        poly = [0] * (N + 1); poly[d * d] = 1
        for i in range(1, d + 1):
            new = [0] * (N + 1)
            for e, c in enumerate(poly):
                if not c: continue
                s = 0
                while e + i * s <= N:
                    r = (s + 1) % m
                    if r: new[e + i * s] += c * r
                    s += 1
            poly = new
        for e in range(N + 1): total[e] += poly[e]
        d += 1
    return total

def partition_numbers(N):
    p = [1] + [0] * N
    for k in range(1, N + 1):
        for n in range(k, N + 1): p[n] += p[n - k]
    return p

if __name__ == '__main__':
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    res = 4 if m == 5 else 5
    L = series_leftovers(N, m); p = partition_numbers(N)
    for n in range(res, N + 1, m):
        if n in (res, res + m, res + 2 * m) or n % 50 in (res, res + 50 % m) or n >= N - m:
            bound = min([p[n] / (K + 1) + p[n] - p[n - m * K] for K in range(1, n // m + 1)] or [p[n]])
            print(f'mod {m} n={n}: leftovers {100*L[n]/p[n]:.2f}% of p(n)   (elementary bound: {100*bound/p[n]:.1f}%)')
