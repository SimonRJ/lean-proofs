"""Mod 7 carries S_d (value at zeta_7 of partitions of 7k+5 with Durfee size <= d), parts in
the basis 1, beta, beta^2 (beta = zeta + 1/zeta), factored."""
import sys
sys.path.insert(0, '.')
import sympy as sp
from carries7 import W
x = sp.symbols('x')
S = [0, 0, 0]
for d in range(1, 8):
    P = W(d)
    parts = [sum(cf[k] * x**((e - 5) // 7) for e, cf in P.items() if e % 7 == 5) for k in range(3)]
    poch = sp.prod([1 - x**i for i in range(1, d + 1)])
    out = []
    for k in range(3):
        S[k] = sp.cancel(S[k] + parts[k] / poch)
        out.append(str(sp.factor(S[k])))
    print(f'd={d}: S = [{out[0]}] + beta*[{out[1]}] + beta^2*[{out[2]}]', flush=True)
