import QuantRateBilinearBase
import QuantRateFormulaAction

/- Each block occurs on the diagonal once, contributing one marginal
for each variable. Off the diagonal each orientation contributes once. -/
noncomputable section
open MeasureTheory Finset
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Outside Outside.FittedReference Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def upperSum {ι : Type} [Fintype ι] [LinearOrder ι] (g : ι → ι → ℂ) : ℂ :=
  ∑ i, ∑ j, if i ≤ j then g i j else 0

section Order
variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem upper_split (g : ι → ι → ℂ) :
    upperSum g = (∑ i, g i i) + ∑ i, ∑ j, if i < j then g i j else 0 := by
  unfold upperSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h (j : ι) : (if i ≤ j then g i j else 0) =
      (if i = j then g i i else 0) + (if i < j then g i j else 0) := by
    rcases lt_trichotomy i j with lt|eq|gt
    · rw [if_pos lt.le,if_neg lt.ne,if_pos lt,zero_add]
    · subst j; simp
    · rw [if_neg (not_le.mpr gt),if_neg gt.ne',if_neg (not_lt.mpr gt.le),add_zero]
  simp_rw [h]
  rw [sum_add_distrib]
  simp

theorem upper_add (g h : ι → ι → ℂ) :
    upperSum (fun i j => g i j + h i j) = upperSum g + upperSum h := by
  unfold upperSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem upper_both (g : ι → ι → ℂ) :
    upperSum g + upperSum (fun i j => g j i) =
      ∑ i, ∑ j, (if i = j then 2 else 1 : ℂ) * g i j := by
  unfold upperSum
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with lt|eq|gt
  · rw [if_pos lt.le,if_neg (not_le.mpr lt),if_neg lt.ne,add_zero,one_mul]
  · subst j; simp [two_mul]
  · rw [if_neg (not_le.mpr gt),if_pos gt.le,if_neg gt.ne',zero_add,one_mul]

end Order

theorem upper_action (f : ℕ → ℕ) (U : Fields a R) (z : Product a) :
    Formula.crossLog f U z + (∑ i, ∑ u, ∑ v, missingLogs f U (fun i => grid R i (z i)) i u v) =
      upperSum (fun i j => ∑ u, ∑ v, B f U i j (grid R i (z i) u,grid R j (z j) v)) := by
  rw [upper_split,add_comm]
  congr 1
  · simp only [B,if_true,logDisk,missingLogs]
  · unfold Formula.crossLog
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : i < j
    · simp only [B,if_neg h.ne,if_pos h,rawInteraction,FiniteSource.oriented]
    · simp only [if_neg h,sum_const_zero]

theorem upper_slices (f : ℕ → ℕ) (U : Fields a R) (z : Product a) :
    upperSum (fun i j => pairing R (B f U i j) i j (z i) (z j)) =
      pairSlices (wallSlice f U z) (crossSlice f U z) univ := by
  rw [upper_split,pairSlices]
  congr 1
  · simp only [B,if_true,wallSlice]
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : i < j
    · simp only [crossSlice,B,if_pos h,if_neg h.ne]
    · simp only [crossSlice,if_neg h]

#print axioms upper_action
#print axioms upper_slices
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
