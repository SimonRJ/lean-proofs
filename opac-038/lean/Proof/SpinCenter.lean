import SpinGood
import SliceSym

/-!
# Reality of the mean on each later compact block

The reflection argument is applied to the full probability law on the
smaller cube. No symmetry assumption on the top trace region is used.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
open scoped ComplexConjugate
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character Reflection EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
open PhaseSum Compact.Slice

variable {a : Sample} {D : Angles a} {s : Fin (tail a) → ℝ} {B L t c : ℝ} {p : Pieces a}

theorem block_neg (N : ℕ) (L : ℝ) :
    MeasurePreserving (fun x : Fin N → ℝ => -x) (blockLaw N L) (blockLaw N L) := by
  have e : (fun x : Fin N → ℝ => -x) ⁻¹' cube N L = cube N L := by
    ext x
    simp only [Set.mem_preimage, cube_iff, Pi.neg_apply, abs_neg]
  have emb : MeasurableEmbedding (fun x : Fin N → ℝ => -x) :=
    (Homeomorph.neg _).measurableEmbedding
  have mp := Compact.Powers.invariant_restrict
    (Measure.measurePreserving_neg (volume : Measure (Fin N → ℝ))) emb _ e
  unfold blockLaw normalised
  apply Compact.Powers.invariant_weight mp emb
  intro x
  simp only [Compact.Slice.weight, Pi.neg_apply, neg_sq, Compact.Powers.delta_reflection]

theorem block_neg_mean {N : ℕ} (q : (Fin N → ℝ) → ℂ)
    (symm : ∀ x, q (-x) = conj (q x)) (L : ℝ) :
    ((∫ x, q x ∂blockLaw N L).re : ℂ) = ∫ x, q x ∂blockLaw N L := by
  apply Complex.conj_eq_iff_re.mp
  rw [← integral_conj]
  simp_rw [← symm]
  exact (block_neg N L).integral_comp (Homeomorph.neg _).measurableEmbedding q

/-- The first slice is charged to the residual instead of being centred.
    The later slices need only be defined continuously on the box. -/
def laterOnly (L : ℝ) (p : Pieces a) : Pieces a :=
  fun i => if i = first a then 0 else (cube (dim a i) L).indicator (p i)

theorem laterOnly_meas (hp : ∀ i, i ≠ first a → ContinuousOn (p i) (cube (dim a i) L))
    (i : Fin (blocks a)) : Measurable (laterOnly L p i) := by
  classical
  unfold laterOnly
  split
  · exact measurable_const
  next hi =>
    have e : (cube (dim a i) L).indicator (p i) =
        (cube (dim a i) L).piecewise (p i) (fun _ => 0) := by
      ext x
      simp [Set.indicator, Set.piecewise]
    rw [e]
    exact (hp i hi).measurable_piecewise continuousOn_const
      (cube_compact _ _).measurableSet

theorem laterOnly_neg (symm : ∀ i, i ≠ first a →
    ∀ x ∈ cube (dim a i) L, p i (-x) = conj (p i x))
    (i : Fin (blocks a)) (x : Coord a i) :
    laterOnly L p i (-x) = conj (laterOnly L p i x) := by
  have e : -x ∈ cube (dim a i) L ↔ x ∈ cube (dim a i) L := by
    simp only [cube_iff, Pi.neg_apply, abs_neg]
  by_cases hi : i = first a
  · simp [laterOnly, hi]
  by_cases hx : x ∈ cube (dim a i) L
  · simp only [laterOnly, if_neg hi, Set.indicator_of_mem hx,
      Set.indicator_of_mem (e.mpr hx), symm i hi x hx]
  · simp only [laterOnly, if_neg hi, Set.indicator_of_not_mem hx,
      Set.indicator_of_not_mem (mt e.mp hx), map_zero]

theorem active_cube {z : Product a} (hz : active D L t z)
    (i : Fin (blocks a)) (hi : i ≠ first a) : z i ∈ cube (dim a i) L := by
  apply cube_iff.mpr
  intro j
  let xy := coords a (byBlock a) z
  have b : ∀ k, |xy.2 k| < L := hz.1
  have rest (i : Fin a.tail.length) (j : Fin (laterDim a i)) : |z i.succ j| ≤ L := by
    have e := coords_rest a (byBlock a) xy.1 xy.2 i j
    simp only [xy, Prod.mk.eta, MeasurableEquiv.symm_apply_apply] at e
    rw [e]
    exact (b _).le
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ k => exact rest k j

def laterSum (p : Pieces a) (z : Product a) :=
  ∑ i ∈ univ.erase (first a), p i (z i)

def laterMean (L : ℝ) (p : Pieces a) : ℝ :=
  ∑ i ∈ univ.erase (first a), (∫ x, laterOnly L p i x ∂blockLaw (dim a i) L).re

theorem meanPart_later (symm : ∀ i, i ≠ first a →
    ∀ x ∈ cube (dim a i) L, p i (-x) = conj (p i x))
    {z : Product a} (hz : active D L t z) :
    meanPart D L t (laterOnly L p) z = laterSum p z - (laterMean L p : ℂ) := by
  unfold meanPart laterSum laterMean
  rw [← Finset.sum_erase_add _ _ (mem_univ (first a)), Complex.ofReal_sum,
    ← Finset.sum_sub_distrib]
  have h0 : laterOnly L p (first a) = 0 := if_pos rfl
  simp only [h0, centre, Pi.zero_apply, integral_zero, sub_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have h := (mem_erase.mp hi).1
  have v : laterOnly L p i (z i) = p i (z i) := by
    rw [laterOnly, if_neg h, Set.indicator_of_mem (active_cube hz i h)]
  rw [coordinateLaw, dif_neg h, v, block_neg_mean _ (laterOnly_neg symm i)]

#print axioms block_neg
#print axioms block_neg_mean
#print axioms meanPart_later
end OPAC038.Torus.Iterated.Fitted.Spin
