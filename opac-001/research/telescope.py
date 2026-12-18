"""Leftover identity: sum_d W_d(q) * prod_{j>d}(1 - q^{5j}) has no q^{5k+4} terms, where
W_d(q) = q^{d^2} prod_{i<=d} (1 + a q^i - a q^{2i} - q^{3i}), a = alpha, a^2 = 1 - a.
Print the exponent-4-mod-5 part of each W_d, as polynomials in Z[alpha]."""
import sys
sys.path.insert(0, '.')
from golden import W, mul, add

def fmt(poly, res=4, m=5):
    items = sorted((e, c) for e, c in poly.items() if e % m == res and c != (0, 0))
    def cs(c):
        a, b = c
        if b == 0: return f'{a}'
        if a == 0: return f'{b}a'
        return f'({a}{b:+d}a)'
    return ' + '.join(f'{cs(c)}q^{e}' for e, c in items)

if __name__ == '__main__':
    for d in range(1, 7):
        P = W(d, 400)
        print(f'd={d}: deg {max(P)}; exponent=4 mod 5 part:')
        print('   ', fmt(P))
