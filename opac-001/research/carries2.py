"""Write each carry part S_d^A, S_d^B as N(x) / prod (1 - x^i): greedy cyclotomic cover of the
denominator from the largest index down, numerator adjusted.  Report the product indices and
whether N has nonnegative coefficients (a hint of a counting interpretation)."""
import sys
sys.path.insert(0, '.')
from core_identity import w_poly
import sympy as sp
x = sp.symbols('x')

def cyclo_exps(den):
    den = sp.Poly(den, x); out = {}
    for k in range(1, 80):
        ph = sp.Poly(sp.cyclotomic_poly(k, x), x)
        while True:
            q, r = sp.div(den, ph)
            if r.is_zero: den = q; out[k] = out.get(k, 0) + 1
            else: break
        if den.degree() == 0: break
    return out, den.LC()

def cover(e):
    e = dict(e); idx = []
    while any(v > 0 for v in e.values()):
        i = max(k for k, v in e.items() if v > 0)
        idx.append(i)
        for k in sp.divisors(i): e[k] = e.get(k, 0) - 1
    return sorted(idx), e     # e may have negative entries -> those go to the numerator

SA = 0; SB = 0
for d in range(1, 15):
    w = w_poly(d, Nmax=5 * 330)
    A = sum(c[0] * x**e for e, c in w.items()); B = sum(c[1] * x**e for e, c in w.items())
    poch = sp.prod([1 - x**i for i in range(1, d + 1)])
    SA = sp.cancel(SA + A / poch); SB = sp.cancel(SB + B / poch)
    for name, S in (('A', SA), ('B', SB)):
        if S == 0: continue
        num, den = sp.fraction(sp.together(S))
        e, lc = cyclo_exps(den)
        idx, extra = cover(e)
        D = sp.prod([1 - x**i for i in idx])
        N = sp.expand(sp.cancel(S * D))
        coeffs = sp.Poly(N, x).all_coeffs()[::-1]
        low = next(i for i, c in enumerate(coeffs) if c)
        nonneg = all(c >= 0 for c in coeffs) or all(c <= 0 for c in coeffs)
        sgn = '+' if sum(coeffs) >= 0 else '-'
        print(f'd={d} {name}: denom prod(1-x^i) i={idx}  numerator x^{low}*({len(coeffs)-low} terms) sign-definite={nonneg}  N(1)={sum(coeffs)}', flush=True)
