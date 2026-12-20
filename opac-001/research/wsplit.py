"""Split w_d(x) = A_d(x) + alpha B_d(x) (alpha = zeta+zeta^-1, mod 5) and print both parts,
factoring out powers of x and (x;x)_j factors where possible (sympy)."""
import sys
sys.path.insert(0, '.')
from core_identity import w_poly
import sympy as sp
x = sp.symbols('x')
for d in range(1, 10):
    w = w_poly(d, Nmax=5 * 200)
    A = sum(c[0] * x**e for e, c in w.items()); B = sum(c[1] * x**e for e, c in w.items())
    print(f'd={d}:  A = {sp.factor(A)}')
    print(f'       B = {sp.factor(B)}', flush=True)
