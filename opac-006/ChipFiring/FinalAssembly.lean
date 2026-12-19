module

public import ChipFiring.GInvariant
public import ChipFiring.Main

@[expose] public section

/-!
# OPAC-006: final assembly, conditional on `SigmaZeroHypothesis`

This file assembles the conditional OPAC-006 theorem from the pieces
proved elsewhere:

* `MoveSeq.hleft_of_sigmaZeroHypothesis` (`GInvariant.lean`): conditional
  on `SigmaZeroHypothesis S hterm`, a chip in a left group `p ≤ k` ends
  at or left of `finalSite k p`;
* the mirror image sequence `MoveSeq.reverse` (`Threshold.lean`), which
  turns the left bound for `S.reverse` into the right bound `hright`
  for `S` (`MoveSeq.hright_of_sigmaZeroHypothesis` below), conditional
  on `SigmaZeroHypothesis S.reverse hterm'`;
* `opac006_of_bounds` (`Main.lean`): terminality plus the two one-sided
  bounds force the exact final arrangement and weak sortedness;
* `MoveSeq.length_le` (`Odometer.lean`): the unconditional termination
  bound on the length of any legal sequence.

The mirror arithmetic is `groupIndex (revLabel x) = 2 * k + 2 -
groupIndex x` (the group sizes `1, 2, …, 2, 1, 2, …, 2, 1` are
palindromic) and `finalSite k (2 * k + 2 - p) = -finalSite k p` for
`p ≤ 2 * k + 2`.  Terminality of the mirror sequence is not an extra
assumption: `MoveSeq.reverse_terminal` derives it from terminality of
`S`, since mirroring negates sites and permutes labels by `revLabel`.
It is nevertheless taken as an explicit hypothesis `hterm'` in the main
theorem, because `SigmaZeroHypothesis S.reverse hterm'` is stated in
terms of a chosen terminality proof for `S.reverse`; the corollary
`opac006_of_sigmaZeroHypothesis_of_terminal` discharges it via
`MoveSeq.reverse_terminal`, so the only genuine remaining hypotheses
are the two instances of `SigmaZeroHypothesis`, one for each
orientation.  (The two instances are a priori different statements:
`SigmaZeroHypothesis` is not visibly invariant under mirroring.)
-/

namespace ChipFiring

variable {k : ℕ}

/-! ## Mirror arithmetic for groups and final sites -/

/-- Label reversal mirrors the group index: group `p` maps to group
`2 * k + 2 - p`.  This is the palindromicity of the group sizes
`1, 2, …, 2, 1, 2, …, 2, 1`. -/
theorem groupIndex_revLabel (x : Label k) :
    groupIndex (revLabel x) = 2 * k + 2 - groupIndex x := by
  have hx := x.isLt
  have hv : (revLabel x).val = 4 * k + 2 - x.val := rfl
  unfold groupIndex
  split_ifs <;> omega

/-- The final site of the mirrored group is the negation of the final
site: `finalSite k (2 * k + 2 - p) = -finalSite k p` for a genuine
group index `p ≤ 2 * k + 2`. -/
theorem finalSite_mirror {p : ℕ} (hp : p ≤ 2 * k + 2) :
    finalSite k (2 * k + 2 - p) = -finalSite k p := by
  unfold finalSite
  rw [Nat.cast_sub hp]
  push_cast
  ring

/-! ## The mirror sequence: positions and terminality -/

namespace MoveSeq

variable (S : MoveSeq k)

/-- The mirror sequence has the same length. -/
theorem reverse_T : S.reverse.T = S.T := rfl

/-- Positions in the mirror sequence are negated positions of the
reversed labels. -/
theorem reverse_pos_apply (t : ℕ) (y : Label k) :
    S.reverse.pos t y = -S.pos t (revLabel y) := rfl

/-- Occupancy in the mirror sequence at site `i` equals occupancy in
the original sequence at site `-i`: mirroring negates sites and
permutes the labels by the involution `revLabel`. -/
theorem count_reverse_pos (t : ℕ) (i : ℤ) :
    count (S.reverse.pos t) i = count (S.pos t) (-i) := by
  calc count (S.reverse.pos t) i
      = ∑ y, if S.pos t (revLabel y) = -i then (1 : ℤ) else 0 := by
        unfold count
        apply Finset.sum_congr rfl
        intro y _
        show (if -S.pos t (revLabel y) = i then (1 : ℤ) else 0) = _
        split_ifs with h₁ h₂ <;> omega
    _ = ∑ y, if S.pos t y = -i then (1 : ℤ) else 0 :=
        Fintype.sum_bijective revLabel
          (Function.Involutive.bijective revLabel_revLabel) _ _
          (fun y => rfl)
    _ = count (S.pos t) (-i) := rfl

/-- The mirror of a terminal sequence is terminal.  This supplies the
`hterm'` in `SigmaZeroHypothesis S.reverse hterm'` from terminality
of `S`, so it is not an extra assumption. -/
theorem reverse_terminal
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) :
    ∀ i, count (S.reverse.pos S.reverse.T) i ≤ 2 := by
  intro i
  rw [reverse_T, count_reverse_pos]
  exact hterm (-i)

/-! ## The right bound, from the left bound for the mirror sequence -/

/-- **Final right bound**, conditional on `SigmaZeroHypothesis` for the
mirror sequence: a chip in a right group `p ≥ k + 2` ends at or right
of `finalSite k p`.  This is `hleft_of_sigmaZeroHypothesis` applied
to `S.reverse` at the mirrored chip `revLabel x`, whose group index
`2 * k + 2 - p` is `≤ k`, transported back through
`groupIndex_revLabel`, `finalSite_mirror`, and
`S.reverse.pos S.reverse.T (revLabel x) = -S.pos S.T x`.  The
statement matches `hright` in `opac006_of_bounds` (`Main.lean`)
verbatim. -/
theorem hright_of_sigmaZeroHypothesis
    (hterm' : ∀ i, count (S.reverse.pos S.reverse.T) i ≤ 2)
    (hH' : SigmaZeroHypothesis S.reverse hterm') :
    ∀ x : Label k, k + 2 ≤ groupIndex x →
      finalSite k (groupIndex x) ≤ S.pos S.T x := by
  intro x hx
  have hp_le : groupIndex x ≤ 2 * k + 2 := groupIndex_le x
  have hgx : groupIndex (revLabel x) ≤ k := by
    rw [groupIndex_revLabel]
    omega
  have h := S.reverse.hleft_of_sigmaZeroHypothesis hterm' hH'
    (revLabel x) hgx
  rw [groupIndex_revLabel, finalSite_mirror hp_le] at h
  change -S.pos S.T (revLabel (revLabel x))
      ≤ -finalSite k (groupIndex x) at h
  rw [revLabel_revLabel] at h
  omega

end MoveSeq

/-! ## The conditional main theorem -/

/-- **OPAC-006, conditional on `SigmaZeroHypothesis` in both
orientations**: with `4 * k + 3` labelled chips at the origin, every
terminal legal sequence (at most two chips at every site, so no
three-chip move is possible) ends in the same weakly sorted
arrangement — group `p` at site `finalSite k p = p - (k + 1)` for
`p = 0, …, 2 * k + 2`, with the middle chip at `0` — and, as for every
legal sequence, its length is at most the total odometer sum
(`MoveSeq.length_le`, so the process always terminates).

The proof feeds `opac006_of_bounds` the left bound
`MoveSeq.hleft_of_sigmaZeroHypothesis` from
`SigmaZeroHypothesis S hterm` and the right bound
`MoveSeq.hright_of_sigmaZeroHypothesis` from
`SigmaZeroHypothesis S.reverse hterm'`.  Terminality `hterm'` of the
mirror sequence follows from `hterm` by `MoveSeq.reverse_terminal`
(see the corollary below); it is explicit here only because
`SigmaZeroHypothesis S.reverse hterm'` is stated relative to it. -/
theorem opac006_of_sigmaZeroHypothesis (S : MoveSeq k)
    (hterm : ∀ i, MoveSeq.count (S.pos S.T) i ≤ 2)
    (hH : SigmaZeroHypothesis S hterm)
    (hterm' : ∀ i, MoveSeq.count (S.reverse.pos S.reverse.T) i ≤ 2)
    (hH' : SigmaZeroHypothesis S.reverse hterm') :
    (∀ x, S.pos S.T x = finalSite k (groupIndex x)) ∧
    (∀ x y : Label k, x ≤ y → S.pos S.T x ≤ S.pos S.T y) ∧
    S.T ≤ ∑ i ∈ Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1),
      odometer k i := by
  obtain ⟨hexact, hsorted⟩ := opac006_of_bounds S hterm
    (S.hleft_of_sigmaZeroHypothesis hterm hH)
    (S.hright_of_sigmaZeroHypothesis hterm' hH')
  exact ⟨hexact, hsorted, S.length_le⟩

/-- `opac006_of_sigmaZeroHypothesis` with terminality of the mirror
sequence discharged by `MoveSeq.reverse_terminal`: the only hypotheses
beyond terminality of `S` are the two instances of
`SigmaZeroHypothesis`, one for each orientation. -/
theorem opac006_of_sigmaZeroHypothesis_of_terminal (S : MoveSeq k)
    (hterm : ∀ i, MoveSeq.count (S.pos S.T) i ≤ 2)
    (hH : SigmaZeroHypothesis S hterm)
    (hH' : SigmaZeroHypothesis S.reverse (S.reverse_terminal hterm)) :
    (∀ x, S.pos S.T x = finalSite k (groupIndex x)) ∧
    (∀ x y : Label k, x ≤ y → S.pos S.T x ≤ S.pos S.T y) ∧
    S.T ≤ ∑ i ∈ Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1),
      odometer k i :=
  opac006_of_sigmaZeroHypothesis S hterm hH _ hH'

end ChipFiring
