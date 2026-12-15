import CompactReflection

/-!
Conditioning and a bounded tilt of a compact block. The measure may
already have been restricted to a good set. Its remaining mass must
be at least one half. No independence is required within the block.
-/
noncomputable section
open MeasureTheory Real
namespace OPAC038.Compact
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {Y H : E → ℝ}

theorem tilt_floor {z t : ℝ} (lo : -z ≤ t) :
    1/30 ≤ exp t + (1/3600)*exp z := by
  have e := Real.exp_le_exp.mpr lo
  rw [Real.exp_neg] at e
  have b := mul_le_mul_of_nonneg_right e (Real.exp_pos z).le
  rw [inv_mul_cancel₀ (Real.exp_pos z).ne'] at b
  apply le_of_mul_le_mul_right _ (Real.exp_pos z)
  linarith only [b,sq_nonneg (exp z - 60)]

theorem conditioned (mass : (1:ℝ)/2 ≤ (μ Set.univ).toReal)
    (m : Measurable H) (my : Measurable Y)
    (pos : ∀ᵐ x ∂μ, 0 ≤ Y x) (bound : ∀ᵐ x ∂μ, |H x| ≤ Y x/2)
    (yi : Integrable (fun x => exp (Y x)) μ) (cap : (∫ x, exp (Y x) ∂μ) ≤ 30) :
    Integrable (fun x => exp (H x)) μ ∧ 1/120 ≤ (∫ x, exp (H x) ∂μ) ∧
    Integrable (fun x => exp (Y x/2) * exp (H x)) μ ∧
    (∫ x, exp (Y x/2) * exp (H x) ∂μ) ≤ 3600 * (∫ x, exp (H x) ∂μ) := by
  have mh : Measurable (fun x => exp (H x)) := Real.continuous_exp.measurable.comp m
  have i : Integrable (fun x => exp (H x)) μ := by
    apply yi.mono' mh.aestronglyMeasurable
    filter_upwards [pos,bound] with x p b
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (by linarith only [p,(abs_le.mp b).2])
  have floor : (1:ℝ)/120 ≤ ∫ x, exp (H x) ∂μ := by
    have a : Integrable (fun _ : E => (1:ℝ)/30) μ := integrable_const _
    have j := yi.const_mul (1/3600:ℝ)
    have b := integral_mono_ae a (i.add j) (by
      filter_upwards [pos,bound] with x px bx
      exact tilt_floor (z:=Y x) (t:=H x) (by linarith only [px,(abs_le.mp bx).1]))
    simp only [Pi.add_apply] at b
    rw [integral_add i j,integral_const_mul,integral_const,smul_eq_mul,measureReal_def] at b
    linarith only [mass,b,cap]
  have comp : ∀ᵐ x ∂μ, exp (Y x/2) * exp (H x) ≤ exp (Y x) := by
    filter_upwards [bound] with x hx
    rw [← Real.exp_add]
    exact exp_le_exp.mpr (by linarith only [(abs_le.mp hx).2])
  have main : Integrable (fun x => exp (Y x/2) * exp (H x)) μ := by
    have test : Measurable (fun x => exp (Y x/2) * exp (H x)) :=
      (continuous_exp.measurable.comp (my.div_const 2)).mul mh
    apply yi.mono' test.aestronglyMeasurable
    filter_upwards [comp] with x hx
    rwa [Real.norm_of_nonneg (by positivity)]
  exact ⟨i,floor,main,(integral_mono_ae main yi comp).trans (by linarith only [cap,floor])⟩

end OPAC038.Compact
