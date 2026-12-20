import QuantMixedPair

/-! The off-diagonal fitted secant with its precise logarithmic rate.
The change from the mixed derivative to the secant costs a dimension
ratio. The depth separation estimate absorbs this loss. -/
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments WindowLaw Coupled Spin FittedReference

theorem inverse_T_sq (a : Sample) : 1/(Saddle.T a.M)^2 ≤ step a.M^2 := by
  obtain ⟨hc,he,hw⟩ := Saddle.cube_facts (Saddle.large a.h a.S.toSampling)
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have le : (Saddle.cube a.M)^2 ≤ (Saddle.T a.M)^2 := by
    rw [← he]
    apply pow_le_pow_left₀ (by linarith only [hc]) _ 2
    simpa using pow_le_pow_right₀ (by linarith only [hc] : 1 ≤ Saddle.cube a.M) (by decide : 1 ≤ 3)
  rw [div_le_iff₀ (by positivity)]
  exact le_trans (le_of_eq (show 1 = step a.M^2 * (Saddle.cube a.M)^2 by
    rw [← mul_pow,hw,one_pow])) (mul_le_mul_of_nonneg_left le (sq_nonneg _))

theorem fitted_secant_power_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        ∀ (u v : Index a → Disk R), ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 →
        ∀ i z, ‖z‖ ≤ 40*R → ∀ j y, ‖y‖ ≤ 40*R → i ≠ j →
        ‖∑ k, s.coeff (laws a R) u v k i z * s.A k j y‖ ≤
          step a.M^2/(16*(blocks a:ℝ)) := by
  have hr : 1 ≤ R := by linarith
  obtain ⟨m,H⟩ := fitted_hierarchy R hr
  obtain ⟨n,G⟩ := fitted_mixed_poly 4 R hR
  refine ⟨m+n,?_⟩
  intro a am bd f hf reg s u v hu hv i z hz j y hy ne
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a hr
  have h : s.Hierarchy R := H a (by omega) bd f hf reg
  let W := fun k => -(s.P (laws a R) u k * s.P (laws a R) v k)⁻¹
  have hw (k : ↥(powers a f)) : ‖W k‖ ≤ 4 := by
    have pu := h.lower _ (support a hr) u hu k
    have pv := h.lower _ (support a hr) v hv k
    have lower := mul_le_mul pu pv (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/2).trans pu)
    unfold W
    rw [norm_neg,norm_inv,norm_mul,←one_div]
    rw [div_le_iff₀ (by linarith only [lower])]
    linarith only [lower]
  have b := G a (by omega) bd f hf reg W hw i z hz j y hy ne
  have pos (i : Index a) : 0 < (s.size i:ℝ) := by
    have l : 16 ≤ s.size i := a.all_large (List.get_mem a.ks i)
    exact_mod_cast (show 0 < s.size i by omega)
  have eq : (∑ k, s.coeff (laws a R) u v k i z * s.A k j y) =
      (s.size j:ℂ)/(s.size i:ℂ) * s.mixedPower W i z j y := by
    have nj : (s.size j:ℂ) ≠ 0 := by exact_mod_cast (pos j).ne'
    rw [FiniteSource.mixedPower,mul_sum]
    refine sum_congr rfl (fun k _ => ?_)
    simp only [FiniteSource.coeff,FiniteSource.num,W,div_eq_mul_inv,mul_inv_rev,inv_pow]
    linear_combination
      (-(s.size i:ℂ)⁻¹^2*(s.multiplicity k:ℂ)*s.A k i z*s.A k j y*
        (s.P (laws a R) v k)⁻¹*(s.P (laws a R) u k)⁻¹) *
      (mul_inv_cancel₀ nj).symm
  have ratio : (s.size j:ℝ) / (s.size i:ℝ) ≤ (Saddle.T a.M)^6 := by
    rw [div_le_iff₀ (pos i),mul_comm]
    exact gap_size_ratio a f j i
  rw [eq,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_right ratio (norm_nonneg _)).trans ?_
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  calc
    _ = ‖s.mixedPower W i z j y‖ * (Saddle.T a.M ^ 4)^2 * (1/(Saddle.T a.M)^2) := by
      field_simp
      ring
    _ ≤ 1/(16*(blocks a:ℝ)) * step a.M^2 :=
      mul_le_mul b (inverse_T_sq a) (by positivity) (by positivity)
    _ = _ := by ring

theorem numerical_kernel_cross (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (u v : Index a → Disk R), ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 →
        ∀ i z, ‖z‖ ≤ 40*R → ∀ j y, ‖y‖ ≤ 40*R → i ≠ j →
        ‖(fittedSource a f).secant (laws a R) u v i z j y‖ ≤
          step a.M^2/(8*(blocks a:ℝ)) := by
  obtain ⟨m,H⟩ := fitted_secant_power_rate R hR
  obtain ⟨n,G⟩ := fitted_pair_decay R hR
  refine ⟨m+n,?_⟩
  intro a am bd f hf reg u v hu hv i z hz j y hy ne
  let s := fittedSource a f
  have p := H a (by omega) bd f hf reg u v hu hv i z hz j y hy ne
  have q := G a (by omega) bd f hf reg i j ne z
  have eq : s.pairKernel i j z y - s.pairKernel i j z 0 =
      s.pairRest i j z y - s.pairRest i j z 0 := by
    simp only [FiniteSource.pairRest,ne,false_and,if_false,add_zero]
    ring
  have h0 : ‖(0:ℂ)‖ ≤ 40*R := by rw [norm_zero];linarith
  rw [FiniteSource.secant,eq]
  refine (norm_add_le _ _).trans ((add_le_add p
    ((norm_sub_le _ _).trans (add_le_add (q y hz hy) (q 0 hz h0)))).trans ?_)
  simp only [div_eq_mul_inv,mul_inv_rev]
  linarith only [show 0 ≤ step a.M^2 * (blocks a:ℝ)⁻¹ by positivity]

#print axioms fitted_secant_power_rate
#print axioms numerical_kernel_cross
end OPAC038.Torus.Iterated.Fitted.Outside
