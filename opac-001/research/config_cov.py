"""Fixed counts for configurations of the pipeline: Glaisher layers x crystal variant."""
import sys
sys.path.insert(0, '.')
from refine import partitions
from durfee_blocks import phi
import glaisher_rule as GR
from crystal_rule import stage2
from crystal_crosscheck_lib import py_move
m = int(sys.argv[1]); n = int(sys.argv[2])
P = [tuple(sorted(l, reverse=True)) for l in partitions(n)]
for layers in ([2], GR.LAYERS[m][:]):
    for pairing in (False, True):
        GR.LAYERS[m] = layers; GR.UCACHE.clear(); cache = {}; fixed = 0
        for l in P:
            if phi(l, m) is not None: continue
            if GR.stageG(l, m) is not None: continue
            if pairing:
                if stage2(l, m, cache) is None: fixed += 1
            else:
                if tuple(py_move(l, m)) == l: fixed += 1
        print(f'mod {m} n={n} layers {layers} pairing {pairing}: fixed {fixed}', flush=True)
