# lean-proofs

Every Lean 4 proof from Simon Watts's problem programme
([simonrj.github.io](https://simonrj.github.io/)), with one folder for every
problem on the site, including those with no Lean work yet.

Each folder is a complete Lean project with its own `lean-toolchain`,
`lakefile` and `lake-manifest.json`, so it builds with exactly the Lean and
Mathlib versions it was written for (some use Lean 4.19.0, some 4.37.0 or
4.37.1). Folders that used to be separate repositories keep their full git
history, README, licence and axiom reports. The
[Lean viewer](https://simonrj.github.io/lean/) on the website reads its files
from here.

## Reusing the Lean proofs

Simon Watts releases his original Lean code and build scripts in this
repository under the [MIT licence](LICENSE). This covers new formalisations
added here, including work in progress. Anyone may copy, modify, distribute
and use this code commercially. Keep the copyright and licence notice in
copies or substantial portions. Include LICENSE when sharing a project separately.

The grant covers only Simon Watts's contributions. Papers, figures, third-party
code and dependencies retain their own terms. Keep the original notices and
credit the source paper separately. A licence does not certify that a proof
has passed verification.

## The problems

| Folder | Problem | What the Lean proves | Lean root | Lean |
| --- | --- | --- | --- | --- |
| [opac-001](opac-001) | Ranks and cranks: the missing bijections | **Partial results.** The problem is open. Dyson's mod 5 rank conjecture is proved in full (`OPAC001.DysonMap.dysonRank5`), plus explicit rank cycles for many sizes | `opac-001` | 4.19.0 |
| [opac-005](opac-005) | The 5-core crank and the BG-rank | **Full proof** (`Opac005.opac005_fixed_bg_rank`, `Opac005.opac005_unrestricted`) | `opac-005` | 4.37.1 |
| [opac-006](opac-006) | Sorting by chip-firing, three at a time | **Full proof** (`ChipFiring.opac006`) | `opac-006` | 4.37.0 |
| [opac-007](opac-007) | Four-chip firing and n ≡ 0 (mod 4) | **Full proof** (`ChipFiring.opac007`) | `opac-007` | 4.37.0 |
| [opac-009](opac-009) | The Schur cone: are nested collections extreme? | **Full proof** (`SchurCone.opac009`) | `opac-009` | 4.37.1 |
| [opac-012](opac-012) | An alternating sum of q-factorials | **Link only.** The proof is David Anderson's, and its repository has no licence that allows copying | (outside) | 4.34.1 |
| [opac-021](opac-021) | A direct proof of the localized Greene theorem | **Full proof** (`opac021_localized_greene`); uses the code in `opac-022` | `opac-021` | 4.37.1 |
| [opac-022](opac-022) | Localized Greene–Kleitman invariants for posets | **Full proof** (`GreeneKleitman.opac022`) | `opac-022` | 4.37.1 |
| [opac-032](opac-032) | When are two zonotopal algebras the same? | **No Lean yet.** Research notes, data and a Lean plan | (none) | none |
| [opac-034](opac-034) | Do sources and sinks suffice for Banff? | **Full proof** (`Banff.banff_eq_banff'`) | `opac-034` | 4.37.0 |
| [opac-035](opac-035) | Are Banff quivers in class P? | **Full proof** (`opac035_banff_subset_classP`); uses the code in `opac-034` | `opac-035` | 4.37.0 |
| [opac-038](opac-038) | Which row of the character table is most negative? | **Full disproof** (`OPAC038.disproof`), with paper, slides and film. One further theorem, `Limit.full_consequences`, is conditional, as its README says | `opac-038/lean` | 4.19.0 |
| [other-01](other-01) | How far apart can two Miura-ori folds be? | **Full proof** (`Miura.diam_flipGraph`) | `other-01/lean` | 4.19.0 |
| [other-02](other-02) | How many Miura-ori patterns allow exactly 8 flips? | **Conditional.** The main theorem is proved from two named premises (`GuptaInputs`, `TransferTables`) that are stated but not proved | `other-02/lean` | 4.19.0 |
| [stanley-05](stanley-05) | Decomposing k-fold acyclic complexes | **Full disproof** (`disproof`) | `stanley-05/project` | 4.19.0 |
| [stanley-06](stanley-06) | Are Cohen–Macaulay complexes partitionable? | **Full disproof** (`Stanley06.stanley06`) | `stanley-06` | 4.37.0 |
| [stanley-20](stanley-20) | The Neggers–Stanley conjecture | **Full disproof** (`disproof`) | `stanley-20/project` | 4.19.0 |
| [stanley-22](stanley-22) | Are claw-free graphs Schur-positive? | **Full disproof** (`Stanley22.disproof`), no Mathlib needed | `stanley-22/lean` | 4.19.0 |
| [stanley-24](stanley-24) | The monotone column permanent conjecture | **Full proof** (`Stanley24.stanley24`) | `stanley-24` | 4.37.1 |

Every other problem on the site also has a folder, so future work has a
place to go: opac-002 to opac-037 (the ones not listed above), stanley-01 to
stanley-25 (likewise) and other-03. Each has a README with the problem, its
status on the site and what to add when Lean work starts.

Every main theorem above depends only on Lean's three standard axioms:
`propext`, `Classical.choice` and `Quot.sound`.

## How to build one folder

You need [elan](https://github.com/leanprover/elan) and git. Clone this
repository, go into the folder's Lean root (the column above), then run:

```sh
lake exe cache get     # download prebuilt Mathlib (skip this for stanley-22)
lake build
lake env lean AxiomCheck.lean
```

The last line prints the axioms each main theorem uses. Some folders name
their check file differently: `CheckAll.lean` (opac-001, opac-038, other-01,
other-02), `Build.lean` (stanley-22, run as `lake env lean -s131072 Build.lean`),
`Stanley05/Main.lean` (stanley-05) and `Stanley20.lean` (stanley-20). Each folder's own README has
the details.

opac-021 and opac-035 use the code in their neighbour folders (`../opac-022`
and `../opac-034`), so build them from a full clone of this repository.

## Automatic checks

The workflow [Lean proofs](.github/workflows/lean.yml) builds every Lean
folder from a clean checkout on each push (opac-001, which is much heavier,
has its own workflow, [opac-001.yml](.github/workflows/opac-001.yml)), each with its own Lean and
Mathlib, and checks that every main theorem uses only the standard axioms.
Where a folder saved an axiom report earlier (`audit.txt`, `types.txt` or
`axioms.txt`), it also checks that nothing has changed.

## Where the folders came from

Until 20 December 2026 most folders were separate repositories named
`SimonRJ/<folder>`, and their git history came here with them.
stanley-05 and stanley-20 were copied from the website repository. The
OPAC-038 paper and Lean project are also archived on Zenodo, which stays the
citable record for that release (its v1.0.0 tag is commit 82a88e6 in this history).

Each folder keeps its own licence and attribution; see its README.
