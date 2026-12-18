"""Does the carry-denominator pattern S_d * (x^{floor(d/2)+1};x)_{ceil(d/2)} in Z[alpha][x] hold
for every residue class of n mod 5, or only for the class 4 (where the full sum vanishes)?"""
import sys
sys.path.insert(0, '.')
from golden import W
import sympy as sp
x = sp.symbols('x')
for res in range(5):
    S = [0, 0]; status = []
    for d in range(1, 13):
        P = W(d, 5 * 300)
        poch = sp.prod([1 - x**i for i in range(1, d + 1)])
        D = sp.prod([1 - x**i for i in range(d // 2 + 1, d + 1)])
        ok = True
        for k in range(2):
            part = sum(c[k] * x**((e - res) // 5) for e, c in P.items() if e % 5 == res)
            S[k] = sp.cancel(S[k] + part / poch)
            num, den = sp.fraction(sp.cancel(S[k] * D))
            if sp.degree(den, x) > 0: ok = False
        status.append('y' if ok else 'n')
    print(f'residue {res}: d=1..12 polynomial after multiplying by (x^(d/2+1);x): {"".join(status)}', flush=True)
