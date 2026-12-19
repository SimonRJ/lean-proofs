Scripts for the m = 7 same-size cycles (`OPAC001/Seven*.lean`, `OPAC001/FullSeven.lean`).
They use `regions.py` and `star.py` from `research/boundary_splitting` (copy them next to these).

- `same7.py D n…`: residual regions up to Durfee size D, grouped by (d, Σ(j+1)r_j); counts left.
- `gen7.py D`: canonical 7-cycles of regions (ranks 0…6), written to `cycles7_dD.json`.
- `gen_lean7.py CH NF`: writes `SevenTableBase.lean`, `SevenTableF*.lean`, `SevenTable.lean`.
- `overlap7.py`: which family members (top cycle, M1, M2a, M2b) lie in table regions.
- `cover7.py n…`: what `full7S` leaves, by Durfee size.
