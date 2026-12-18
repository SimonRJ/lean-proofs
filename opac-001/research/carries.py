"""Partial sums S_d = sum_{j<=d} w_j(x)/(x;x)_j of the core identity (mod 5), split into the
rational part and the alpha part, simplified as rational functions."""
import sys
sys.path.insert(0, '.')
from core_identity import w_poly
import sympy as sp
x = sp.symbols('x')
SA = 0; SB = 0
for d in range(1, 12):
    w = w_poly(d, Nmax=5 * 260)
    A = sum(c[0] * x**e for e, c in w.items()); B = sum(c[1] * x**e for e, c in w.items())
    poch = sp.prod([1 - x**i for i in range(1, d + 1)])
    SA = sp.factor(sp.cancel(SA + A / poch)); SB = sp.factor(sp.cancel(SB + B / poch))
    print(f'd={d}: S_A = {SA}', flush=True)
    print(f'      S_B = {SB}', flush=True)
