import FittedQuantifiers
import TransportReality

/-!
# Fitted compact reference probabilities

Each law is the expected empirical measure of all the clipped real
coordinates under the full Gaussian Vandermonde ensemble on [-3R,3R].
In particular, the first law uses the full width, without conditioning
on the sum of coordinates. There is no free reference law in this
construction.
-/
noncomputable section
open MeasureTheory Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside.FittedReference
open Shift Compact.Powers Compact.Slice Coupled.Reality

variable {N : ℕ} {R : ℝ}

def coord (R : ℝ) (i : Fin N) (x : Fin N → ℝ) : ℂ := (clip R (x i) : ℝ)

theorem coord_cont (R : ℝ) (i : Fin N) : Continuous (coord R i) := by
  unfold coord clip
  fun_prop

theorem clip_neg (hR : 1 ≤ R) (x : ℝ) : clip R (-x) = -clip R x := by
  unfold clip
  rcases le_total x (-R) with h|h
  · rw [min_eq_left (by linarith : R ≤ -x), max_eq_right (by linarith : -R ≤ R),
      min_eq_right (by linarith : x ≤ R), max_eq_left h,neg_neg]
  rcases le_total x R with k|k
  · rw [min_eq_right (by linarith : -x ≤ R), max_eq_right (by linarith : -R ≤ -x),
      min_eq_right k, max_eq_right h]
  · rw [min_eq_right (by linarith : -x ≤ R), max_eq_left (by linarith : -x ≤ -R),
      min_eq_left k, max_eq_right (by linarith : -R ≤ R)]

theorem coord_mirror (hR : 1 ≤ R) (i : Fin N) (x : Fin N → ℝ) :
    coord R i (-x) = mirror (coord R i x) := by
  simp [coord,mirror,clip_neg hR]

def reference (N : ℕ) (R : ℝ) : Measure ℂ :=
  (N : ENNReal)⁻¹ • ∑ i : Fin N, (law (gaussian N (3*R)) N).map (coord R i)

theorem evaluate (N : ℕ) (R : ℝ) {U : Set ℂ} (hU : MeasurableSet U) :
    reference N R U = (N : ENNReal)⁻¹ *
      ∑ i : Fin N, law (gaussian N (3*R)) N ((coord R i) ⁻¹' U) := by
  rw [reference,Measure.smul_apply,smul_eq_mul,Measure.finset_sum_apply]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  exact Measure.map_apply (coord_cont R i).measurable hU

theorem probability (hN : 1 ≤ N) (hR : 1 ≤ R) : IsProbabilityMeasure (reference N R) := by
  haveI := rank_probability hN hR hN
  constructor
  rw [evaluate _ _ MeasurableSet.univ]
  simp only [Set.preimage_univ,measure_univ,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (show N ≠ 0 by omega)) (ENNReal.natCast_ne_top _)

theorem support_real (N : ℕ) (hR : 1 ≤ R) :
    ∀ᵐ z ∂reference N R, ‖z‖ ≤ R ∧ z.im = 0 := by
  rw [ae_iff]
  have hm : MeasurableSet {z : ℂ | ¬(‖z‖ ≤ R ∧ z.im = 0)} :=
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_eq Complex.continuous_im continuous_const)).isOpen_compl.measurableSet
  rw [evaluate _ _ hm]
  have hz (i : Fin N) : (coord R i) ⁻¹' {z : ℂ | ¬(‖z‖ ≤ R ∧ z.im = 0)} = ∅ := by
    ext x
    simp [coord,clip_limit (by linarith : 0 < R)]
  simp only [hz,measure_empty,sum_const_zero,mul_zero]

theorem symmetric (N : ℕ) (hR : 1 ≤ R) :
    MeasurePreserving mirror (reference N R) (reference N R) := by
  refine ⟨mirror_cont.measurable,?_⟩
  ext U hU
  rw [Measure.map_apply mirror_cont.measurable hU, evaluate _ _ (mirror_cont.measurable hU),
    evaluate _ _ hU]
  congr 1
  apply sum_congr rfl
  intro i _
  have he : coord R i ⁻¹' (mirror ⁻¹' U) =
      (fun x : Fin N → ℝ => -x) ⁻¹' (coord R i ⁻¹' U) := by
    ext x
    simp only [Set.mem_preimage,coord_mirror hR]
  rw [he]
  have p := law_reflection N N (3*R)
  rw [← Measure.map_apply p.measurable ((coord_cont R i).measurable hU),p.map_eq]

variable (a : Sample)

def laws (a : Sample) (R : ℝ) (i : Index a) : Measure ℂ :=
  reference (width a i) R

theorem width_pos (i : Index a) : 1 ≤ width a i := by
  rw [width_eq]
  exact le_trans (by norm_num : 1 ≤ 16) (a.all_large (List.get_mem _ _))

theorem prob (hR : 1 ≤ R) (i : Index a) : IsProbabilityMeasure (laws a R i) :=
  probability (width_pos a i) hR

theorem support (hR : 1 ≤ R) (i : Index a) : ∀ᵐ z ∂laws a R i, ‖z‖ ≤ R :=
  (support_real (width a i) hR).mono fun _ hz => hz.1

theorem symm (hR : 1 ≤ R) (i : Index a) :
    MeasurePreserving mirror (laws a R i) (laws a R i) :=
  symmetric (width a i) hR

#print axioms prob
#print axioms support
#print axioms symm
end OPAC038.Torus.Iterated.Fitted.Outside.FittedReference

