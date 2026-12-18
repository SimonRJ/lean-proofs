"""w_d(x) is divisible by (x;x)_{floor(d/2)} (mod 5); u_d = w_d / (x;x)_{floor(d/2)}.
Then E_d = u_d / (x^{floor(d/2)+1}; x)_{ceil(d/2)}: after cancelling t-parts <= d/2, what is
left per t-vector (t with parts in (d/2, d]) is the minimal representation of u_d's coefficient.
Leftover at n = 5k+4:  sum_d sum_e q_d(k-e) cost(u_d[e]),  q_d = #partitions into parts in (d/2,d]."""
import sys
sys.path.insert(0, '.')
from core_identity import w_poly

def cost(a, b):
    n2 = max(0, -a, -b); return a + 2 * b + 5 * n2

def divide(w, j, M):
    """divide dense coefficient list (pairs) by (x;x)_j exactly"""
    c = [list(w.get(e, (0, 0))) for e in range(M + 1)]
    for i in range(1, j + 1):          # divide by (1 - x^i): multiply by 1/(1-x^i)
        for e in range(i, M + 1):
            c[e][0] += c[e - i][0]; c[e][1] += c[e - i][1]
    return c

def parts_series(lo, hi, M):
    s = [1] + [0] * M
    for i in range(lo, hi + 1):
        for e in range(i, M + 1): s[e] += s[e - i]
    return s

K = int(sys.argv[1])
U = {}
d = 1
while d * d <= 5 * K + 4:
    w = w_poly(d, Nmax=5 * 400)
    deg = max(w)
    c = divide(w, d // 2, deg + 5 * K)
    tail = [e for e in range(deg + 1, deg + 5 * K + 1) if c[e] != [0, 0]]
    u = {e: tuple(c[e]) for e in range(deg + 1) if c[e] != [0, 0]}
    U[d] = u
    print(f'd={d}: divisible by (x;x)_{d//2}: {not tail};  u_d has {len(u)} terms, max |coef| {max(max(abs(a), abs(b)) for a, b in u.values())}', flush=True)
    d += 1
for k in range(4, K + 1, 4):
    tot = 0
    for d, u in U.items():
        qd = parts_series(d // 2 + 1, d, K)
        tot += sum(qd[k - e] * cost(*c) for e, c in u.items() if e <= k)
    print(f'n={5*k+4}: leftover after t-shifts by parts <= d/2: {tot}', flush=True)

if len(sys.argv) > 2:
    def fmt(a, b):
        if b == 0: return f'{a}'
        if a == 0: return f'{b}α' if b not in (1, -1) else ('α' if b == 1 else '-α')
        return f'({a}{b:+d}α)'
    for d, u in U.items():
        print(f'u_{d} = ' + ' + '.join(f'{fmt(*c)}x^{e}' for e, c in sorted(u.items())))
