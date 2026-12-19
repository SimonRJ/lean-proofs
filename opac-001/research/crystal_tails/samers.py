import os
HERE = os.path.dirname(os.path.abspath(__file__))
import sys
from collections import Counter, defaultdict
sys.path.insert(0, HERE)
from tails2 import run
m, d = int(sys.argv[1]), int(sys.argv[2])
tgt = {5: 4, 7: 5}[m]
out, groups = run(m, d, tgt)
print('m', m, 'd', d, 'tail stats', dict(out))
tot_pairs = tot_same = 0
for C in sorted(groups):
    T = groups[C]
    n = Counter(L % m for rs, hw, L, ks in T)
    pairs = sum(min(n[l], n[m-l]) for l in range(1, (m+1)//2))
    # same-rs pairing
    byrs = defaultdict(Counter)
    for rs, hw, L, ks in T: byrs[rs][L % m] += 1
    same = sum(min(c[l], c[m-l]) for c in byrs.values() for l in range(1, (m+1)//2))
    tot_pairs += pairs; tot_same += same
print('complementary pairs', tot_pairs, 'of which possible inside one rs', tot_same)
