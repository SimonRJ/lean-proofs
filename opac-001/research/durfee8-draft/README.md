# Durfee 8 stage: completed (these are the original draft files)

These files are the Durfee 8 step of the boundary-splitting cascade. They live outside
`OPAC001/` on purpose, so `lake build` does not try to build them.

Status (2026-12-19):

- `CrossFams8Families.lean`: the 32 new families (`famH0`–`famH9`, `famK0`–`famK5`,
  `famFz0`–`famFz10`, `famFp0`–`famFp4`) with their `Fam.Good` proofs. This file compiled
  standalone (imports `OPAC001.CrossFam` only) with no errors and no `sorry`.
- `SameTable8C0..7`, `SameTable8Base`: the 14,824 same-size cycles at Durfee size 8 and the
  lookup table. Compiled.
- `SameTable8F0`–`SameTable8F19`: kernel checks for the first 4,000 cycles. Compiled and passed.
- `SameTable8F20`–`SameTable8F74`, `SameTable8.lean`, `SameCycles8.lean`: NOT yet compiled. Each
  table file needs about 4.5 GB of memory and 2 minutes; build them one or two at a time.
- The union of these with `casAll` (the Durfee ≤ 7 rule in `OPAC001/CrossFams.lean`) is not
  written into the library yet; `research/boundary_splitting/gen_fams.py` generates it.

Python checks (`research/boundary_splitting/d8check.py`, `d8cover.py`): up to n = 159, 1,768 new
cycles, all valid and distinct, and what is left matches the predicted remainder S_8 exactly.

To finish: move these files back into `OPAC001/`, build the `SameTable8F*` files, then
`SameTable8`, `SameCycles8`, and regenerate `OPAC001/CrossFams.lean` with `gen_fams.py`.

OPAC-001 remains OPEN.

**Completed (2026-12-19, afternoon).** The design data were regenerated from the scripts in
`research/boundary_splitting` (`lo8.py` → `d8design.py` → `gen_d8fams.py` → `d8fams.json`;
identical 32 families, remainder equal to the predicted S₈). All 75 `SameTable8F*` files,
`SameTable8` and `SameCycles8` compile; `gen_fams.py` output is split into
`OPAC001/CrossFamsA.lean`, `CrossFamsB.lean`, `CrossFamsC.lean` and `CrossFams.lean` (final rule
`casAll8`). The copies in this folder are kept only as the record of the draft.
