"""Generate the chunked kernel checks for the m = 7 small-n coverage (OPAC001/CoverSeven*.lean).
Partitions of n are split by their largest parts until each chunk has at most LIMIT partitions."""
import sys
from functools import lru_cache
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 350

@lru_cache(None)
def P(n, k):
    if n == 0: return 1
    return sum(P(n - j, j) for j in range(1, min(k, n) + 1))

def name(n, pre): return 'c%d_%s' % (n, '_'.join(map(str, pre))) if pre else 'cov%d' % n

def build(n, k):
    """Return (list of lemma texts in dependency order)."""
    out = []
    def go(pre):
        s = sum(pre); R = n - s; kmax = pre[-1] if pre else n
        F = n - len(pre)
        lst = ' :: '.join(map(str, pre))
        arg = '(%s :: t)' % lst if pre else 't'
        stmt = '∀ t ∈ gen %d %d %d, CovL %d %s' % (F, kmax, R, k, arg)
        if P(R, kmax) <= LIMIT or R == 0:
            out.append('set_option maxRecDepth 100000 in\ntheorem %s : %s := by decide +kernel\n' % (name(n, pre), stmt))
            return
        B = min(kmax, R)
        for j in range(1, B + 1):
            go(pre + [j])
        kids = ', '.join('%s t ht' % name(n, pre + [j]) for j in range(1, B + 1))
        out.append(('theorem %s : %s :=\n  gen_split (P := fun t => CovL %d %s) (by norm_num) fun j hj1 hj2 t ht => by\n'
                    '    have hj : j ≤ %d := by norm_num at hj2; omega\n'
                    '    interval_cases j\n    exacts [%s]\n') % (name(n, pre), stmt, k, arg, B, kids))
    go([])
    return out

if __name__ == '__main__':
    for n, k in ((26, 3), (33, 4)):
        lem = build(n, k)
        print(n, len(lem), 'lemmas', sum(1 for x in lem if 'decide' in x), 'leaves')

def header(doc, imports):
    return ('/-\nCopyright (c) 2026 Simon Watts. Released under the MIT licence.\n\n' + doc +
            '\n-/\n' + ''.join('import %s\n' % i for i in imports) +
            '\nnamespace OPAC001\nnamespace InertSeven\n\n')

FOOT = '\nend InertSeven\n\nend OPAC001\n'

def write_files():
    small = ''.join('set_option maxRecDepth 100000 in\ntheorem cov%d : ∀ l ∈ gen %d %d %d, CovL %d l := by decide +kernel\n'
                    % (n, n, n, n, k) for n, k in ((5, 0), (12, 1), (19, 2)))
    open('OPAC001/CoverSevenB.lean', 'w').write(header(
        '# Coverage for `n = 5, 12, 19, 26` (kernel checks over all partitions, in chunks)',
        ['OPAC001.CoverSevenA']) + small + '\n' + '\n'.join(build(26, 3)) + FOOT)
    lem = build(33, 4)
    leaves = [x for x in lem if 'decide' in x]
    inner = [x for x in lem if 'decide' not in x]
    NF = 3
    per = (len(leaves) + NF - 1) // NF
    names = []
    for f in range(NF):
        nm = 'CoverSevenC%d' % f
        names.append('OPAC001.' + nm)
        open('OPAC001/%s.lean' % nm, 'w').write(header(
            '# Coverage for `n = 33`, part %d of %d (kernel checks in chunks)' % (f + 1, NF),
            ['OPAC001.CoverSevenA']) + '\n'.join(leaves[f * per:(f + 1) * per]) + FOOT)
    open('OPAC001/CoverSevenC.lean', 'w').write(header(
        '# Coverage for `n = 33`: the chunks put together', names) + '\n'.join(inner) + FOOT)

if __name__ == '__main__' and len(sys.argv) > 2 and sys.argv[2] == 'write':
    write_files()
