"""Cross-check Lean's starPerm (list level, by #eval) against glaisher_star.py without P*."""
import sys, subprocess
sys.path.insert(0, '.')
from refine import partitions
import glaisher_star as GS
GS.LAYERS[:] = [2, 3]
jobs = [(5, 14), (5, 19), (5, 24), (5, 29), (7, 12), (7, 19), (7, 26)]
lines = ['import OPAC001.GlaisherStarFive', 'import OPAC001.GlaisherStarSeven', 'open OPAC001',
         'set_option maxHeartbeats 0',
         'def st (m : ℕ) (T2 : STable m 2) (T3 : STable m 3) (l : List ℕ) : List ℕ :=',
         '  if ∃ i, BlockAt m (durf l) (armOf l) (legOf l) i then blockMove m l',
         '  else if GAts (layerS2 T2) (durf l) (armOf l) (legOf l) then gMoveS (layerS2 T2) l',
         '  else if GAts (layerS3 T3 T2) (durf l) (armOf l) (legOf l) then gMoveS (layerS3 T3 T2) l',
         '  else crystalMoveO starOrder m l']
expect = []
for m, n in jobs:
    P = [tuple(sorted(l, reverse=True)) for l in partitions(n)]
    lit = '[' + ','.join('[' + ','.join(map(str, l)) + ']' for l in P) + ']'
    T = 'sTable52 sTable53' if m == 5 else 'sTable72 sTable73'
    lines.append(f'#eval do\n  IO.println "BEGIN"\n  for l in ({lit} : List (List ℕ)) do\n    IO.println (toString (st {m} {T} l))\n  IO.println "END"')
    expect.append([list(GS.full(l, m)[0]) for l in P])
open('/tmp/sc.lean', 'w').write('\n'.join(lines) + '\n')
out = subprocess.run('cd /home/claude/opac-001 && source ~/.elan/env && lake env lean /tmp/sc.lean',
                     shell=True, capture_output=True, text=True, executable='/bin/bash')
blocks = out.stdout.split('BEGIN')[1:]
assert len(blocks) == len(jobs), out.stdout[-2000:] + out.stderr[-2000:]
for (m, n), blk, e in zip(jobs, blocks, expect):
    got = [eval(x) for x in blk.split('END')[0].strip().split('\n')]
    P = [list(sorted(l, reverse=True)) for l in partitions(n)]
    print(f'mod {m} n={n}: {len(got)} partitions, Lean moves {sum(1 for a, b in zip(got, P) if a != b)}, mismatches with Python: {sum(1 for a, b in zip(got, e) if a != b)}', flush=True)
