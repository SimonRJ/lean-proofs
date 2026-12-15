import FittedReference
import EmpiricalKernels

/-!
# Moments of the clipped expected empirical law

The deterministic law used in the transport and the centre subtracted
in the bivariate series have the same moments, with full block size as
the normalisation. The identity includes the restored top coordinate.
-/
noncomputable section
open MeasureTheory Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside.FittedReference
open Shift Compact.Powers Compact.Slice Coupled.Reality

variable {N : ℕ} {R : ℝ}

theorem mean_zero (N : ℕ) (hR : 1 ≤ R) : (∫ z, z ∂reference N R) = 0 := by
  have h := (symmetric N hR).integral_comp mirror_emb (fun z : ℂ => z)
  have hneg : (∫ z, mirror z ∂reference N R) = ∫ z, -z ∂reference N R := by
    apply integral_congr_ae
    filter_upwards [support_real N hR] with z hz
    change -starRingEnd ℂ z = -z
    congr 1
    apply Complex.ext
    · exact Complex.conj_re z
    · simp [hz.2]
  change (∫ z, mirror z ∂reference N R) = _ at h
  rw [hneg,integral_neg] at h
  linear_combination (-1/2 : ℂ) * h

theorem reference_moment (hN : 1 ≤ N) (hR : 1 ≤ R) (j : ℕ) :
    (N : ℂ) * (∫ z, z^(j+1) ∂reference N R) =
      (average (gaussian N (3*R)) N (clippedPower R j) : ℂ) := by
  let μ := law (gaussian N (3*R)) N
  haveI : IsProbabilityMeasure μ := rank_probability hN hR hN
  have hz := gaussian_pos hN (by linarith : 1 ≤ 3*R) N
  have hp : 0 < R := by linarith
  have m : Continuous (fun z : ℂ => z^(j+1)) := continuous_id'.pow _
  have hi (i : Fin N) : Integrable (fun x => coord R i x ^ (j+1)) μ := by
    apply (integrable_const (R^(j+1))).mono' (((coord_cont R i).pow _).aestronglyMeasurable)
    filter_upwards with x
    rw [norm_pow,coord,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (clip_limit hp _) _
  have hj (i : Fin N) (_ : i ∈ (univ : Finset (Fin N))) :
      Integrable (fun z : ℂ => z^(j+1)) (μ.map (coord R i)) :=
    (integrable_map_measure m.aestronglyMeasurable (coord_cont R i).measurable.aemeasurable).mpr
      (hi i)
  have em (i : Fin N) :
      (∫ z, z^(j+1) ∂μ.map (coord R i)) = ∫ x, coord R i x ^ (j+1) ∂μ :=
    integral_map (coord_cont R i).measurable.aemeasurable m.aestronglyMeasurable
  change (N : ℂ) * (∫ z, z^(j+1) ∂((N:ENNReal)⁻¹ • ∑ i, μ.map (coord R i))) = _
  rw [integral_smul_measure,integral_finset_sum_measure hj]
  simp_rw [em]
  rw [← integral_finset_sum univ (fun i _ => hi i)]
  rw [ENNReal.toReal_inv,ENNReal.toReal_natCast,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (show N ≠ 0 by omega)),
    one_mul,← law_average hz,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Compact.Powers.S,coord,clippedPower,Complex.ofReal_sum,Complex.ofReal_pow]

theorem fluct_identity (hN : 1 ≤ N) (hR : 1 ≤ R) (x : Fin N → ℝ) (j : ℕ) :
    Spin.KernelPair.fluct (gaussian N (3*R)) R x (j+1) =
      (∑ i, coord R i x ^ (j+1)) - (N:ℂ) * (∫ z, z^(j+1) ∂reference N R) := by
  rw [reference_moment hN hR j]
  simp only [Spin.KernelPair.fluct,Compact.Powers.S,coord,clippedPower,Complex.ofReal_sub,Complex.ofReal_sum,
    Complex.ofReal_pow]

theorem fitted_moment (a : Sample) (hR : 1 ≤ R) (i : Index a) (j : ℕ) :
    (width a i:ℂ) * (∫ z, z^(j+1) ∂laws a R i) =
      (average (gaussian (width a i) (3*R)) (width a i) (clippedPower R j) : ℂ) :=
  reference_moment (width_pos a i) hR j

#print axioms mean_zero
#print axioms reference_moment
#print axioms fluct_identity
#print axioms fitted_moment
end OPAC038.Torus.Iterated.Fitted.Outside.FittedReference

