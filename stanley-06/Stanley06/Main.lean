module

public import Stanley06.CohenMacaulay
public import Stanley06.NotPartitionable

@[expose] public section

/-!
# Stanley-06: main theorem

Duval–Goeckner–Klivans–Martin's complex `C3` is Cohen–Macaulay but not
partitionable, disproving Stanley's Partitionability Conjecture
(Stanley problem 6).
-/

namespace Stanley06

/-- **Stanley-06, disproved.**  There exists a pure Cohen–Macaulay
simplicial complex that is not partitionable: the explicit complex `C3`
of Duval–Goeckner–Klivans–Martin (arXiv:1504.04279, Theorem 3.5), with
16 vertices and 42 tetrahedral facets. -/
theorem stanley06 :
    ∃ Δ : Complex (Fin 16), Δ.Pure ∧ CohenMacaulay Δ ∧ ¬ Partitionable Δ :=
  ⟨C3, C3_pure, C3_cohenMacaulay, C3_not_partitionable⟩

/-- Stanley's Partitionability Conjecture is false: not every
Cohen–Macaulay complex is partitionable. -/
theorem not_all_cohenMacaulay_partitionable :
    ¬ ∀ (V : Type) [DecidableEq V] [LinearOrder V] [Fintype V]
      (Δ : Complex V), CohenMacaulay Δ → Partitionable Δ := by
  intro h
  exact C3_not_partitionable (h (Fin 16) C3 C3_cohenMacaulay)

end Stanley06
