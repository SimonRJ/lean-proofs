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

