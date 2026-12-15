import SpinRectangle
/-!
# Exact first differences on a cube of probability lists

For a source list and a reference list, F(s) denotes the functional when
precisely the indices in s have been changed to their source laws.
All estimates are deterministic, with no noncollision hypothesis.
-/
noncomputable section
open Finset
namespace OPAC038.Torus.Iterated.Fitted.Spin.Rectangle

variable {ι : Type*} [DecidableEq ι]

def inc (F : Finset ι → ℂ) (i : ι) (s : Finset ι) := F (insert i s) - F s

variable (F : Finset ι → ℂ) (Y : ι → ℝ) (D : ℝ)

/-- One row of the rectangular differences, telescoped over earlier blocks. -/
theorem row (hd : 0 ≤ D)
    (h : ∀ (i j : ι) (s : Finset ι), i ≠ j → i ∉ s → j ∉ s →
      ‖inc F i (insert j s) - inc F i s‖ ≤ D * (Y i * Y j))
    (i : ι) (s : Finset ι) (hi : i ∉ s) :
    ‖inc F i s - inc F i ∅‖ ≤
      D/2 * ((s.card : ℝ) * Y i^2 + ∑ j ∈ s, Y j^2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hh := not_or.mp (mt mem_insert.mpr hi)
    have b := h i j s hh.1 hh.2 hj
    have q : ‖inc F i (insert j s) - inc F i s‖ ≤ D/2*(Y i^2 + Y j^2) := by
      nlinarith only [b,mul_nonneg hd (sq_nonneg (Y i - Y j))]
    rw [card_insert_of_not_mem hj, sum_insert hj, Nat.cast_add, Nat.cast_one]
    rw [show inc F i (insert j s) - inc F i ∅ =
      inc F i (insert j s) - inc F i s + (inc F i s - inc F i ∅) by ring]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add q (ih hh.2)).trans_eq (by ring)

/-- Subtract each exact one-block slice. Every unordered pair contributes
    once, at a possibly different background list. -/
theorem residual (hd : 0 ≤ D)
    (h : ∀ (i j : ι) (s : Finset ι), i ≠ j → i ∉ s → j ∉ s →
      ‖inc F i (insert j s) - inc F i s‖ ≤ D * (Y i * Y j))
    (s : Finset ι) :
    ‖F s - F ∅ - ∑ i ∈ s, (F {i} - F ∅)‖ ≤
      ((s.card : ℝ)-1) * D/2 * ∑ i ∈ s, Y i^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi, sum_insert hi, sum_insert hi, Nat.cast_add, Nat.cast_one]
    have ident :
        F (insert i s) - F ∅ - ((F {i} - F ∅) + ∑ j ∈ s, (F {j} - F ∅)) =
          (inc F i s - inc F i ∅) + (F s - F ∅ - ∑ j ∈ s, (F {j} - F ∅)) := by
      simp only [inc, insert_empty_eq]
      ring
    rw [ident]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (row F Y D hd h i s hi) ih).trans_eq (by ring)

#print axioms row
#print axioms residual
end OPAC038.Torus.Iterated.Fitted.Spin.Rectangle

