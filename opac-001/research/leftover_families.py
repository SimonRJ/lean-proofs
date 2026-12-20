"""Leftover families of the Durfee block rule ('low' blocks). A family is (d, s) with
s_i = 5 t_i + (r_i - 1); its leftover part is a product of chains of lengths r_i in {1..4}
and contributes a fixed multiset of rank residues. Print families and residue counts."""
import sys
from collections import Counter, defaultdict
sys.path.insert(0, '.')
from refine import partitions, rank
from durfee_blocks import decompose, mults, phi

def fam_of(l):
    d, A, B = decompose(l)
    a = mults(A, d); b = mults(B, d)
    return d, tuple(x + y for x, y in zip(a, b))

if __name__ == '__main__':
    for n in [int(x) for x in sys.argv[1:]] or [4, 9, 14]:
        fams = defaultdict(Counter); members = defaultdict(list)
        for l in partitions(n):
            if phi(l) is None:
                f = fam_of(l); fams[f][rank(l) % 5] += 1; members[f].append(l)
        print(f'== n={n}: {len(fams)} leftover families, {sum(sum(c.values()) for c in fams.values())} leftovers')
        for f, c in sorted(fams.items()):
            d, s = f
            r = tuple((x + 1) % 5 or 5 for x in s)
            t = tuple((x + 1) // 5 if (x + 1) % 5 else 0 for x in s)
            print(f'  d={d} s={s} r={tuple((x+1)%5 for x in s)} t={tuple((x+1)//5 for x in s)} residues={[c[i] for i in range(5)]}  e.g. {members[f][:4]}')
