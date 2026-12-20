"""Mod 7 analogue of the carries: W_d(q) = q^{d^2} prod_{i<=d} P(q^i), P(y) = sum_{r<=5} [r+1] y^r
in Z[beta] (beta = zeta+zeta^-1, beta^3 = -beta^2 + 2 beta + 1). w_d(x): exponents = 5 mod 7.
S_d = sum_{j<=d} w_j/(x;x)_j, split into the 1, beta, beta^2 parts; check the denominator."""
import sys
import sympy as sp
x = sp.symbols('x')
K = int(sys.argv[1]) if len(sys.argv) > 1 else 40      # x-degree kept
NM = 7 * K + 5

def fmul(u, v):   # elements of Z[beta] as (a,b,c) = a + b beta + c beta^2
    a, b, c = u; p, q, r = v
    t = [a*p, a*q + b*p, a*r + b*q + c*p, b*r + c*q, c*r]     # coefficients of beta^0..4
    # beta^3 = 1 + 2beta - beta^2 ; beta^4 = beta + 2beta^2 - beta^3 = -1 - beta + 3beta^2
    return (t[0] + t[3] - t[4], t[1] + 2*t[3] - t[4], t[2] - t[3] + 3*t[4])
def fadd(u, v): return tuple(x_ + y_ for x_, y_ in zip(u, v))
Q = [(1,0,0), (0,1,0), (-1,0,1), (1,0,-1), (0,-1,0), (-1,0,0)]   # [1]..[6]

def W(d):
    P = {d * d: (1, 0, 0)}
    for i in range(1, d + 1):
        N = {}
        for e, cf in P.items():
            for r in range(6):
                e2 = e + i * r
                if e2 <= NM: N[e2] = fadd(N.get(e2, (0,0,0)), fmul(cf, Q[r]))
        P = N
    return P

S = [0, 0, 0]
for d in range(1, 12):
    if d * d > NM: break
    P = W(d)
    parts = [sum(cf[k] * x**((e - 5) // 7) for e, cf in P.items() if e % 7 == 5) for k in range(3)]
    poch = sp.prod([1 - x**i for i in range(1, d + 1)])
    D = sp.prod([1 - x**i for i in range(d // 2 + 1, d + 1)])
    out = []
    for k in range(3):
        S[k] = sp.cancel(S[k] + parts[k] / poch)
        num, den = sp.fraction(sp.cancel(S[k] * D))
        out.append('poly' if sp.degree(den, x) == 0 else f'NOT poly (den {sp.factor(den)})')
    print(f'd={d}: S_d * prod_(i>d/2)(1-x^i) parts: {out}', flush=True)
