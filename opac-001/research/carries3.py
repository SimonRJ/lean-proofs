"""N_d = S_d * prod_{i=floor(d/2)+1}^{d} (1-x^i), printed as coefficient lists (A part, B part)."""
import sys
sys.path.insert(0, '.')
from core_identity import w_poly
import sympy as sp
x = sp.symbols('x')
SA = 0; SB = 0
for d in range(1, 13):
    w = w_poly(d, Nmax=5 * 300)
    A = sum(c[0] * x**e for e, c in w.items()); B = sum(c[1] * x**e for e, c in w.items())
    poch = sp.prod([1 - x**i for i in range(1, d + 1)])
    SA = sp.cancel(SA + A / poch); SB = sp.cancel(SB + B / poch)
    D = sp.prod([1 - x**i for i in range(d // 2 + 1, d + 1)])
    NA = sp.Poly(sp.expand(sp.cancel(SA * D)), x); NB = sp.Poly(sp.expand(sp.cancel(SB * D)), x)
    def show(P):
        c = P.all_coeffs()[::-1]
        if not any(c): return '0'
        lo = next(i for i, v in enumerate(c) if v)
        return f'x^{lo}·{c[lo:]}'
    print(f'd={d}: NA = {show(NA)}\n      NB = {show(NB)}', flush=True)
