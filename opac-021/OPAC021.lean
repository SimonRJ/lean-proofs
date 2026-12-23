module

public import GreeneKleitman.Main

@[expose] public section

/-!
# OPAC-021: localized Greene theorem

Lu, *A Generalization of the Greene–Kleitman Duality Theorem*,
arXiv:2101.11078, Corollary 7.1: for a permutation `σ`, the gains of
`A*` (ascent scores of disjoint subsequences) and `D*` (longest
descending subsequences in consecutive blocks) are conjugate
partitions of `n`.

The shared formalisation lives in
[lean-proofs/opac-022](https://github.com/SimonRJ/lean-proofs/tree/main/opac-022),
which this project depends on; see that folder's README for statement
fidelity and the proof outline. This file re-exports the OPAC-021
theorem under its own name.
-/

/-- **OPAC-021** (Lu Corollary 7.1): localized Greene theorem. -/
theorem opac021_localized_greene {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Antitone (GreeneKleitman.lamStar σ) ∧
    Antitone (GreeneKleitman.muStar σ) ∧
      (∑ i ∈ Finset.range n, GreeneKleitman.lamStar σ i = n) ∧
      (∑ i ∈ Finset.range n, GreeneKleitman.muStar σ i = n) ∧
      (∀ i ≥ n, GreeneKleitman.lamStar σ i = 0 ∧
        GreeneKleitman.muStar σ i = 0) ∧
      GreeneKleitman.IsConjugate (n := n)
        (GreeneKleitman.lamStar σ) (GreeneKleitman.muStar σ) :=
  GreeneKleitman.opac021 σ
