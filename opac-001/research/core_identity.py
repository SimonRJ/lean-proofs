"""The core identity behind the leftovers.
W_d(q) = q^{d^2} prod_{i<=d} (1 + a q^i - a q^{2i} - q^{3i}), a = alpha (a^2 = 1 - a).
Its exponent-4-mod-5 part is q^4 w_d(q^5). OPAC-001's leftover equidistribution (= the
Atkin-Swinnerton-Dyer theorem mod 5) is exactly:  sum_{d>=1} w_d(x) / (x;x)_d = 0."""
import sys
sys.path.insert(0, '.')
from golden import W, mul, add

def w_poly(d, Nmax=310):
    P = W(d, Nmax)
    out = {}
    for e, c in P.items():
        if e % 5 == 4: out[(e - 4) // 5] = c
    return out

def series_inv_poch(d, M):
    """coefficients of 1/(x;x)_d up to x^M (integers)."""
    c = [1] + [0] * M
    for i in range(1, d + 1):
        for k in range(i, M + 1): c[k] += c[k - i]
    return c

if __name__ == '__main__':
    M = 60
    total = [(0, 0)] * (M + 1)
    for d in range(1, 22):
        w = w_poly(d)
        inv = series_inv_poch(d, M)
        if d <= 7:
            terms = ' + '.join(f'{c}x^{e}' for e, c in sorted(w.items()))
            print(f'w_{d}(x) = {terms}')
        for e, c in w.items():
            for k in range(0, M + 1 - e):
                total[e + k] = add(total[e + k], mul(c, (inv[k], 0)))
    print('sum_d w_d(x)/(x;x)_d, coefficients x^0..x^%d:' % M, 'all zero' if all(t == (0, 0) for t in total) else total)
