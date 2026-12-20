import QuantRateWallSum
import QuantLogReflect

/-! One masked functional containing the reference constant, the
power-log remainder, the same-block contrasts, and one cross contrast
per unordered pair. The independent reference variables are exchanged
before comparing the two possible orderings of a mixed increment. -/
noncomputable section
open MeasureTheory Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Spin.Empirical Coupled
open FittedReference

variable {a : Sample} {R : ℝ}

theorem raw_swap (f : ℕ → ℕ) (U : Fields a R) {i j : Index a} (ne : i ≠ j)
    (x y : ℂ) : rawInteraction f U j i (y,x) = rawInteraction f U i j (x,y) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · simp only [rawInteraction,FiniteSource.oriented,if_pos lt,if_neg (not_lt_of_ge lt.le)]
  · simp only [rawInteraction,FiniteSource.oriented,if_pos gt,if_neg (not_lt_of_ge gt.le)]

theorem pairing_flip (hR : 1 ≤ R) (f : ℕ → ℕ) (U : Fields a R) {i j : Index a}
    (ne : i ≠ j) (x : Coord a i) (y : Coord a j) :
    QuantSeries.pairing R (rawInteraction f U j i) j i y x =
      QuantSeries.pairing R (rawInteraction f U i j) i j x y := by
  haveI := probability (QuantSeries.full i x).positive hR
  haveI := probability (QuantSeries.full j y).positive hR
  unfold QuantSeries.pairing QuantSeries.bilinear
  rw [sum_comm]
  refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => ?_))
  rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with p
  simp only [KernelPair.sample,KernelPair.contrast,Prod.fst_swap,Prod.snd_swap,raw_swap f U ne]
  ring

def wallSlice (f : ℕ → ℕ) (U : Fields a R) (z : Product a) (i : Index a) :=
  QuantSeries.pairing R (logDisk f U i) i i (z i) (z i)

def crossSlice (f : ℕ → ℕ) (U : Fields a R) (z : Product a) (i j : Index a) :=
  if i < j then QuantSeries.pairing R (rawInteraction f U i j) i j (z i) (z j) else 0

def pairSlices {ι : Type} (g : ι → ℂ) (k : ι → ι → ℂ) (I : Finset ι) :=
  (∑ i ∈ I, g i) + ∑ i ∈ I, ∑ j ∈ I, k i j

def centredH (f : ℕ → ℕ) (U : Fields a R) (base : ℂ) : Functional a :=
  fun I z => base + QuantLog.fittedH f U I z +
    pairSlices (wallSlice f U z) (crossSlice f U z) I

theorem centred_empty (f : ℕ → ℕ) (U : Fields a R) (base : ℂ) :
    centredH f U base ∅ 0 = base := by
  simp [centredH,pairSlices,QuantLog.fittedH,QuantLog.powers,QuantLog.traceAt,QuantLog.remainder]

theorem centred_single (f : ℕ → ℕ) (U : Fields a R) (base : ℂ) (i : Index a) (x : Coord a i) :
    centredH f U base {i} (single i x) - centredH f U base ∅ 0 =
      QuantLog.fittedH f U {i} (single i x) - QuantLog.fittedH f U ∅ 0 +
      QuantSeries.pairing R (logDisk f U i) i i x x := by
  simp only [centredH,pairSlices,sum_singleton,sum_empty,crossSlice,lt_self_iff_false,if_false,
    wallSlice,show single i x i = x by simp [single]]
  ring

theorem centred_masked (f : ℕ → ℕ) (U : Fields a R) (base : ℂ) (z : Product a)
    (I : Finset (Index a)) :
    masked (centredH f U base) z I = base + masked (QuantLog.fittedH f U) z I +
      pairSlices (wallSlice f U z) (crossSlice f U z) I := by
  unfold masked centredH
  congr 1
  unfold pairSlices
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl (fun i hi => ?_)
    simp only [wallSlice,if_pos hi]
  · refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
    simp only [crossSlice,if_pos hi,if_pos hj]

theorem pairSlices_inc {ι : Type} [DecidableEq ι] (g : ι → ℂ) (k : ι → ι → ℂ)
    {i : ι} {I : Finset ι} (hi : i ∉ I) :
    Rectangle.inc (pairSlices g k) i I =
      g i + k i i + ∑ j ∈ I, k i j + ∑ j ∈ I, k j i := by
  simp only [Rectangle.inc,pairSlices,sum_insert hi,sum_add_distrib]
  ring

theorem centred_inc (f : ℕ → ℕ) (U : Fields a R) (base : ℂ) (z : Product a)
    {i : Index a} {I : Finset (Index a)} (hi : i ∉ I) :
    Rectangle.inc (masked (centredH f U base) z) i I =
      Rectangle.inc (masked (QuantLog.fittedH f U) z) i I +
      (wallSlice f U z i + crossSlice f U z i i +
        ∑ j ∈ I, crossSlice f U z i j + ∑ j ∈ I, crossSlice f U z j i) := by
  rw [← pairSlices_inc _ _ hi]
  simp only [Rectangle.inc,centred_masked]
  ring

theorem centred_rectangle (hR : 1 ≤ R) (f : ℕ → ℕ) (U : Fields a R) (base : ℂ)
    (z : Product a) {i j : Index a} {I : Finset (Index a)}
    (hne : i ≠ j) (hi : i ∉ I) (hj : j ∉ I) :
    Rectangle.inc (masked (centredH f U base) z) i (insert j I) -
      Rectangle.inc (masked (centredH f U base) z) i I =
    Rectangle.inc (masked (QuantLog.fittedH f U) z) i (insert j I) -
      Rectangle.inc (masked (QuantLog.fittedH f U) z) i I +
      QuantSeries.pairing R (rawInteraction f U i j) i j (z i) (z j) := by
  have both : i ∉ insert j I := by simp [hne,hi]
  have e : crossSlice f U z i j + crossSlice f U z j i =
      QuantSeries.pairing R (rawInteraction f U i j) i j (z i) (z j) := by
    rcases lt_or_gt_of_ne hne with lt|gt
    · simp only [crossSlice,if_pos lt,if_neg (not_lt_of_ge lt.le),add_zero]
    · simp only [crossSlice,if_pos gt,if_neg (not_lt_of_ge gt.le),zero_add]
      exact pairing_flip hR f U hne _ _
  rw [centred_inc _ _ _ _ both,centred_inc _ _ _ _ hi,sum_insert hj,sum_insert hj,← e]
  ring

#print axioms centred_empty
#print axioms centred_single
#print axioms centred_rectangle
end OPAC038.Torus.Iterated.Fitted.Outside
