"""Independent check: turn each string certificate into a rank cycle for OPAC-001.
sigma' moves one step up each string (top wraps to bottom). tau swaps (n) and (1^n).
sigma = tau sigma' tau must raise Dyson's rank by 1 mod m and satisfy sigma^m = id."""
import json, glob, re, sys
sys.path.insert(0, '.')
from refine import partitions, rank, conj
from local_strings import mrank, d

for f in sorted(glob.glob('certificates/cert_m*_n*.json'), key=lambda s: tuple(map(int, re.findall(r'\d+', s)))):
    m, n = map(int, re.findall(r'\d+', f))
    S = [[tuple(l) for l in s] for s in json.load(open(f))]
    allp = sorted(partitions(n)); flat = sorted(l for s in S for l in s)
    assert flat == allp, f
    up = {}
    for s in S:
        assert len(s) == m
        for i, l in enumerate(s): up[l] = s[(i + 1) % m]
        for a, b in zip(s, s[1:]): assert mrank(b, n) == mrank(a, n) + 1 and d(a, b) == 1
    Sset = set(tuple(s) for s in S)
    assert all(tuple(conj(l) for l in reversed(s)) in Sset for s in S)
    top, bot = (n,), (1,) * n
    tau = lambda l: bot if l == top else top if l == bot else l
    sigma = {l: tau(up[tau(l)]) for l in allp}
    assert sorted(sigma.values()) == allp
    for l in allp:
        assert (rank(sigma[l]) - rank(l) - 1) % m == 0
        x = l
        for _ in range(m): x = sigma[x]
        assert x == l
        # dihedral: c sigma c = sigma^-1
        assert sigma[conj(sigma[conj(l)])] == l
    print(f'mod {m}, n = {n}: {len(S)} strings, rank cycle verified (rank +1 mod {m}, sigma^{m} = id, c sigma c = sigma^-1)')
