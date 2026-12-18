"""Cross-check Lean's stage3 (block -> Glaisher doubling layer -> crystal along strings) by #eval
against the Python rule restricted to the same layers; also report coverage of this
Lean-verified map."""
import sys, subprocess
sys.path.insert(0, '.')
from refine import partitions
from durfee_blocks import phi
import glaisher_rule as GR
from crystal_crosscheck_lib import py_move

def py_stage3(l, m):
    if phi(l, m) is not None: return tuple(phi(l, m)), 'block'
    q = GR.stageG(l, m)
    if q is not None: return tuple(q), 'glaisher'
    q = tuple(py_move(l, m))
    return q, ('crystal' if q != l else 'fixed')

if __name__ == '__main__':
    GR.LAYERS[5] = [2, 3]; GR.LAYERS[7] = [2, 3]
    mode = sys.argv[1]
    if mode == 'check':
        jobs = [(5, 14), (5, 19), (5, 24), (5, 29), (7, 12), (7, 19), (7, 26)]
        lines = ['import OPAC001.GlaisherFive', 'import OPAC001.GlaisherSeven', 'open OPAC001', 'set_option maxHeartbeats 0',
                 'def st (m : ℕ) (T2 : GTable m 2) (T3 : GTable m 3) (l : List ℕ) : List ℕ :=',
                 '  if ∃ i, BlockAt m (durf l) (armOf l) (legOf l) i then blockMove m l',
                 '  else if GAt (layer2 T2) (durf l) (armOf l) (legOf l) then gMove (layer2 T2) l',
                 '  else if GAt (layer3 T3 T2) (durf l) (armOf l) (legOf l) then gMove (layer3 T3 T2) l',
                 '  else crystalMove m l']
        expect = []
        for m, n in jobs:
            P = [tuple(sorted(l, reverse=True)) for l in partitions(n)]
            lit = '[' + ','.join('[' + ','.join(map(str, l)) + ']' for l in P) + ']'
            G = 'gTable52 gTable53' if m == 5 else 'gTable72 gTable73'
            lines.append(f'#eval do\n  IO.println "BEGIN"\n  for l in ({lit} : List (List ℕ)) do\n    IO.println (toString (st {m} {G} l))\n  IO.println "END"')
            expect.append([list(py_stage3(l, m)[0]) for l in P])
        open('/tmp/gc.lean', 'w').write('\n'.join(lines) + '\n')
        out = subprocess.run('cd /home/claude/opac-001 && source ~/.elan/env && lake env lean /tmp/gc.lean',
                             shell=True, capture_output=True, text=True, executable='/bin/bash')
        blocks = out.stdout.split('BEGIN')[1:]
        assert len(blocks) == len(jobs), out.stdout[:2000] + out.stderr[:2000]
        for (m, n), blk, e in zip(jobs, blocks, expect):
            got = [eval(x) for x in blk.split('END')[0].strip().split('\n')]
            P = [list(sorted(l, reverse=True)) for l in partitions(n)]
            moved = sum(1 for a, b in zip(got, P) if a != b)
            print(f'mod {m} n={n}: {len(got)} partitions, Lean moves {moved}, mismatches with Python: {sum(1 for a, b in zip(got, e) if a != b)}')
    else:
        m = int(sys.argv[2])
        from collections import Counter
        for n in map(int, sys.argv[3:]):
            K = Counter(py_stage3(tuple(sorted(l, reverse=True)), m)[1] for l in partitions(n))
            tot = sum(K.values())
            print(f'mod {m} n={n}: block {K["block"]} glaisher {K["glaisher"]} crystal {K["crystal"]} fixed {K["fixed"]} ({100*K["fixed"]/tot:.2f}%)', flush=True)
