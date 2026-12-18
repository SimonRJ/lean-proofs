"""Coverage of the Lean-verified stage-2 permutation (block rule + crystal moves along strings)."""
import sys
sys.path.insert(0, '.')
from refine import partitions
from durfee_blocks import phi
from crystal_crosscheck_lib import py_move
m = int(sys.argv[1])
for n in map(int, sys.argv[2:]):
    P = list(partitions(n)); blk = alg = 0
    for l in P:
        if phi(l, m) is not None: blk += 1
        elif tuple(py_move(tuple(sorted(l, reverse=True)), m)) != tuple(sorted(l, reverse=True)): alg += 1
    print(f'mod {m} n={n}: p={len(P)} block={blk} along-strings={alg} fixed={len(P)-blk-alg} ({100*(len(P)-blk-alg)/len(P):.1f}%)', flush=True)
