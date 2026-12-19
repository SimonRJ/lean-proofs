# Small-n coverage checks (Lean)

Generators for the Lean files that prove the rules are complete for small n
(RESEARCH.md §27). Run from the repository root.

- `gen_cover7.py 350 write`: writes `OPAC001/CoverSevenB.lean` and `OPAC001/CoverSevenC*.lean`
  (all partitions of 5, 12, 19, 26, 33, in chunks of at most 350).
- `codes7.py`: the same-size keys met by partitions of n ≤ 33 (the list `codes7` in
  `CoverSevenA.lean`, sorted into table order).
- `gen_cover5.py 39`: writes `OPAC001/CoverFiveA.lean`, `OPAC001/CoverFiveB*.lean` and
  `OPAC001/CoverFive.lean` (all partitions of 4, 9, …, 39).

The kernel checks run at about 35 partitions per second and need up to 4.8 GB per file.
