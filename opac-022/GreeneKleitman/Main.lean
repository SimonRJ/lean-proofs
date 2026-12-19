module

public import GreeneKleitman.Trajectory
public import GreeneKleitman.Cor71

@[expose] public section

/-!
# OPAC-021/022: assembly of the main theorems

This module assembles the two headline results of Frank Y. Lu,
*A Generalization of the Greene–Kleitman Duality Theorem*,
arXiv:2101.11078:

* **OPAC-022** (Lu, Theorem 2.1), proved in `GreeneKleitman.Trajectory`
  as `opac022` and restated here as `lu_theorem_2_1`: for generalized
  Greene–Kleitman data `D : GreeneData n` (a strict partial order `lt`
  on `Fin n` together with a transitive relation `C` satisfying Lu's
  conditions (1)–(3) after reindexing by `h`; see `GreeneKleitman.Basic`),
  the gains `D.lam i = D.A' (i + 1) - D.A' i` and
  `D.mu i = D.D' (i + 1) - D.D' i` (0-indexed, so `D.lam i` is Lu's
  `λ_{i+1}`) are antitone, each sums to `n` over `i < n`, vanish for
  `i ≥ n`, and are conjugate: `D.mu q = #{i < n | q < D.lam i}`.
  Thus `D.lam` and `D.mu` are conjugate partitions of `n`.

* **OPAC-021** (Lu, Corollary 7.1, the localized Greene theorem),
  proved here as `opac021` by specializing `opac022` to the localized
  data of a permutation `σ : Equiv.Perm (Fin n)` and applying the
  identifications of `GreeneKleitman.Cor71`: `Astar σ k` is the maximum
  sum of `asc` scores over `k` pairwise disjoint subsequences of the
  word `σ 0 … σ (n - 1)`, `Dstar σ k` is the maximum sum of `desc`
  scores over the `k` consecutive blocks of a decomposition of the
  word (empty blocks allowed; `Dstar σ 0 = 0` by convention), and the
  gains `lamStar σ i = Astar σ (i + 1) - Astar σ i`,
  `muStar σ i = Dstar σ (i + 1) - Dstar σ i` are conjugate partitions
  of `n`, with conjugacy in the form
  `IsConjugate (lamStar σ) (muStar σ)`, i.e.
  `muStar σ q = #{i < n | q < lamStar σ i}` for all `q`.

OPAC-021 as posed asks for a direct proof of the localized theorem
avoiding the box–ball system; that is a property of the proof route,
not of the proposition.  The proof formalised here follows Lu's
route — the general Theorem 2.1 via a min-cost-flow argument in the
spirit of Frank's proof of Greene–Kleitman, specialised in
Corollary 7.1 — and uses no box–ball dynamics.
-/

namespace GreeneKleitman

variable {n : ℕ}

/-- **OPAC-022** (Lu, Theorem 2.1, reindexed form): for generalized
Greene–Kleitman data `D : GreeneData n`, the gains
`D.lam i = D.A' (i + 1) - D.A' i` and `D.mu i = D.D' (i + 1) - D.D' i`
are antitone, each sums to `n` over `i < n`, vanish for `i ≥ n`, and
are conjugate, `D.mu q = #{i < n | q < D.lam i}`; that is, they are
conjugate partitions of `n`.  This is a restatement of `opac022`,
proved in `GreeneKleitman.Trajectory`. -/
theorem lu_theorem_2_1 (D : GreeneData n) :
    Antitone D.lam ∧ Antitone D.mu ∧
      (∑ i ∈ Finset.range n, D.lam i = n) ∧
      (∑ i ∈ Finset.range n, D.mu i = n) ∧
      (∀ i ≥ n, D.lam i = 0 ∧ D.mu i = 0) ∧
      (∀ q, D.mu q =
        ((Finset.range n).filter fun i => q < D.lam i).card) :=
  opac022 D

/-- **OPAC-021** (Lu, Corollary 7.1, localized Greene's theorem): for
a permutation `σ` of `Fin n`, the gains
`lamStar σ i = Astar σ (i + 1) - Astar σ i` and
`muStar σ i = Dstar σ (i + 1) - Dstar σ i` of the localized invariants
`Astar` (maximum `asc`-sum over disjoint subsequences) and `Dstar`
(maximum `desc`-sum over consecutive blocks) are antitone, each sums
to `n` over `i < n`, vanish for `i ≥ n`, and are conjugate partitions
of `n`: `IsConjugate (lamStar σ) (muStar σ)`, i.e.
`muStar σ q = #{i < n | q < lamStar σ i}` for all `q`.

The proof specialises `opac022` (Lu, Theorem 2.1) to the localized
data `localizedData σ` and transfers the conclusion to `Astar`/`Dstar`
via `opac021_of_main`, which encodes the identifications
`Astar σ k = (localizedData σ).A' k` and
`Dstar σ k = (localizedData σ).D' k` proved in `GreeneKleitman.Cor71`.
No box–ball machinery is used. -/
theorem opac021 (σ : Equiv.Perm (Fin n)) :
    Antitone (lamStar σ) ∧ Antitone (muStar σ) ∧
      (∑ i ∈ Finset.range n, lamStar σ i = n) ∧
      (∑ i ∈ Finset.range n, muStar σ i = n) ∧
      (∀ i ≥ n, lamStar σ i = 0 ∧ muStar σ i = 0) ∧
      IsConjugate (n := n) (lamStar σ) (muStar σ) := by
  obtain ⟨hlam_anti, hmu_anti, hlam_sum, hmu_sum, hzero, hconj⟩ :=
    opac022 (localizedData σ)
  exact opac021_of_main σ hlam_anti hmu_anti hlam_sum hmu_sum hzero hconj

/-- Lu, Corollary 7.1 (localized Greene's theorem), as a restatement
of `opac021`. -/
theorem lu_corollary_7_1 (σ : Equiv.Perm (Fin n)) :
    Antitone (lamStar σ) ∧ Antitone (muStar σ) ∧
      (∑ i ∈ Finset.range n, lamStar σ i = n) ∧
      (∑ i ∈ Finset.range n, muStar σ i = n) ∧
      (∀ i ≥ n, lamStar σ i = 0 ∧ muStar σ i = 0) ∧
      IsConjugate (n := n) (lamStar σ) (muStar σ) :=
  opac021 σ

end GreeneKleitman
