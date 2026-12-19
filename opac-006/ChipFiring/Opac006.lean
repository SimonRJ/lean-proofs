module

public import ChipFiring.Inclusion
public import ChipFiring.FinalAssembly

@[expose] public section

/-!
# OPAC-006: main theorem

Unconditional statement: every terminal legal sequence of three-chip
moves with `4k + 3` labelled chips ends in the unique weakly sorted
arrangement, with the exact final site of every chip determined by its
group, and every legal sequence has length at most the odometer sum
(termination bound).

See `README.md` for the statement, statement fidelity, and proof outline.
-/

namespace ChipFiring

/-- **OPAC-006** (Klivans–Liscio, Theorem 3.13 with `4k + 3` chips):
for a terminal sequence `S` (every site contains at most two chips at
the end), every chip ends at the final site of its group, the terminal
arrangement is weakly sorted, and the length of `S` is at most the
odometer sum. -/
theorem opac006 {k : ℕ} (S : MoveSeq k)
    (hterm : ∀ i, MoveSeq.count (S.pos S.T) i ≤ 2) :
    (∀ x, S.pos S.T x = finalSite k (groupIndex x)) ∧
    (∀ x y : Label k, x ≤ y → S.pos S.T x ≤ S.pos S.T y) ∧
    S.T ≤ ∑ i ∈ Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1),
      odometer k i :=
  opac006_of_sigmaZeroHypothesis_of_terminal S hterm
    (S.sigmaZeroHypothesis hterm)
    (S.reverse.sigmaZeroHypothesis (S.reverse_terminal hterm))

end ChipFiring
