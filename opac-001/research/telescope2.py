"""T_d(q) = sum_{d'<=d} W_{d'}^{(4)}(q) prod_{d'<j<=d} (1 - q^{5j}), exact in Z[alpha][q].
The leftover identity is equivalent to: lowest degree of T_d -> infinity."""
import sys
sys.path.insert(0, '.')
from golden import W, mul, add

def pmul(P, Q, Nmax):
    R = {}
    for e1, c1 in P.items():
        for e2, c2 in Q.items():
            e = e1 + e2
            if e <= Nmax: R[e] = add(R.get(e, (0, 0)), mul(c1, c2))
    return {e: c for e, c in R.items() if c != (0, 0)}

def padd(P, Q):
    R = dict(P)
    for e, c in Q.items(): R[e] = add(R.get(e, (0, 0)), c)
    return {e: c for e, c in R.items() if c != (0, 0)}

def part4(P): return {e: c for e, c in P.items() if e % 5 == 4}

def show(P, k=8):
    items = sorted(P.items())[:k]
    return ' + '.join(f'{c}q^{e}' for e, c in items) + (' + ...' if len(P) > k else '')

if __name__ == '__main__':
    Nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    T = {}
    for d in range(1, 15):
        if d * d > Nmax: break
        T = pmul(T, {0: (1, 0), 5 * d: (-1, 0)}, Nmax) if T else {}
        T = padd(T, part4(W(d, Nmax)))
        low = min(T) if T else None
        # divide by (1-q^5) repeatedly to see the product structure
        print(f'd={d}: lowest exponent {low}; T_d = {show(T)}', flush=True)
