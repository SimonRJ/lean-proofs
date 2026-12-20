"""Find affine lattice maps proving that H18 (doubled) satisfies FE_1:  K(zq) = q z^2 K(z) - 2 z^{-1}(1-qz^2) j(z;q).
Monomial types of K:  A1: z^{n-3j} q^{EA}, A2: z^{3j-n} q^{EA} on A = {0<=j<=n/2};
                      B1: z^{n-3j+1} q^{EB}, B2: z^{3j-n-1} q^{EB} on B = {1<=j<=n/2}.
A monomial z^a q^E of K(zq) is z^a q^{E+a}; it must equal q z^2 * (z^{a-2} q^{E+a-1}) for a monomial of K."""
import itertools, sympy as sp
n, j = sp.symbols('n j')
EA = (n**2 - 3*j**2 + n - j) / 2; EB = (n**2 - 3*j**2 + n + j) / 2
types = {'A1': (n - 3*j, EA, 'A'), 'A2': (3*j - n, EA, 'A'), 'B1': (n - 3*j + 1, EB, 'B'), 'B2': (3*j - n - 1, EB, 'B')}
R = range(-3, 4)
found = []
for src, (a, E, reg) in types.items():
    for dst, (a2, E2, reg2) in types.items():
        for c in itertools.product(R, repeat=6):
            nn = c[0]*n + c[1]*j + c[2]; jj = c[3]*n + c[4]*j + c[5]
            if c[0]*c[4] - c[1]*c[3] not in (1, -1): continue
            if sp.expand(a2.subs({n: nn, j: jj}, simultaneous=True) - (a - 2)) != 0: continue
            if sp.expand(E2.subs({n: nn, j: jj}, simultaneous=True) - (E + a - 1)) != 0: continue
            found.append((src, dst, c))
for f in found: print(f)
