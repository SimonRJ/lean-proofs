"""Cross-check: Lean's crystalMove (OPAC001/Crystal.lean) against the Python crystal stage
(along-strings part) on all partitions of n. Writes a Lean file that #evals crystalMove."""
import sys, subprocess
sys.path.insert(0, '.')
from refine import partitions
from durfee_blocks import phi
from handover_rules import encode, decode
from crystal_rule import string_info, move

def py_move(l, m):
    if phi(l, m) is not None: return l
    d, r, c, t = encode(l, m)
    r = tuple(r); c = tuple(c)
    up, down = string_info(r, c)
    L = up + down + 1; pos = down; full = (L // m) * m
    if pos >= full: return l
    u = pos // m
    newpos = m * u + ((pos - m * u + (m + 1) // 2) % m)
    return tuple(decode(d, list(r), list(move(r, c, newpos - pos)), list(t), m))

jobs = [(5, 14), (5, 19), (5, 24), (7, 12), (7, 19)]
lines = ['import OPAC001.Crystal', 'open OPAC001']
expect = []
for m, n in jobs:
    P = [tuple(sorted(l, reverse=True)) for l in partitions(n)]
    lit = '[' + ','.join('[' + ','.join(map(str, l)) + ']' for l in P) + ']'
    lines.append(f'#eval do\n  IO.println "BEGIN"\n  for l in ({lit} : List (List ℕ)) do\n    IO.println (toString (crystalMove {m} l))\n  IO.println "END"')
    expect.append([list(py_move(l, m)) for l in P])
open('/tmp/cc.lean', 'w').write('\n'.join(lines) + '\n')
out = subprocess.run('cd /home/claude/opac-001 && source ~/.elan/env && lake env lean /tmp/cc.lean',
                     shell=True, capture_output=True, text=True, executable='/bin/bash')
blocks = out.stdout.split('BEGIN')[1:]
assert len(blocks) == len(jobs), out.stdout[:2000] + out.stderr[:2000]
for (m, n), blk, e in zip(jobs, blocks, expect):
    got = [eval(x) for x in blk.split('END')[0].strip().split('\n')]
    moved = sum(1 for a, b in zip(got, [list(sorted(l, reverse=True)) for l in partitions(n)]) if a != b)
    mism = sum(1 for a, b in zip(got, e) if a != b)
    print(f'mod {m} n={n}: {len(got)} partitions, Lean moves {moved}, mismatches with Python: {mism}')
