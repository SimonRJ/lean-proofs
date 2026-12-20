import CompactPhase

/-!
A reflected block gives a centred statistic. An exponential moment for
a single nonnegative majorant supplies the weighted second moment. The
linear contribution to the moment generating function vanishes.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Compact

theorem phase_majorant {w v z : ℝ} (hz : 0 ≤ z) (hv : v ≤ 1/2) (small : |w| ≤ v*z) :
    w^2 * exp |w| ≤ 16*v^2*exp z := by
  have b : z/4 ≤ exp (z/4) := by linarith only [Real.add_one_le_exp (z/4)]
  have d := pow_le_pow_left₀ (by positivity) b 2
  rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(z/4)=z/2 by push_cast;ring] at d
  have e := pow_le_pow_left₀ (abs_nonneg _) small 2
  rw [sq_abs,mul_pow] at e
  have a : w^2 ≤ 16*v^2*exp (z/2) := by
    linarith only [e,mul_le_mul_of_nonneg_left d (sq_nonneg v)]
  have c : |w| ≤ z/2 := by linarith only [small,mul_le_mul_of_nonneg_right hv hz]
  apply (mul_le_mul a (Real.exp_le_exp.mpr c) (exp_pos _).le (by positivity)).trans
  rw [mul_assoc (16*v^2),← Real.exp_add,add_halves]

theorem reflected {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {W Y : E → ℝ} {K v : ℝ} {σ : E → E}
    (sym : MeasurePreserving σ μ μ) (odd : ∀ᵐ x ∂μ, W (σ x) = -W x)
    (mw : Measurable W)
    (pos : ∀ᵐ x ∂μ, 0 ≤ Y x) (small : ∀ᵐ x ∂μ, |W x| ≤ v*Y x)
    (hv : v ≤ 1/2) (hi : Integrable (fun x => exp (Y x)) μ)
    (cap : (∫ x, exp (Y x) ∂μ) ≤ K) :
    Centered μ W (16*K*v^2) := by
  have wi : Integrable W μ := by
    apply hi.mono' mw.aestronglyMeasurable
    filter_upwards [pos,small] with x hx ax
    rw [Real.norm_eq_abs]
    linarith only [ax,hx,Real.add_one_le_exp (Y x),mul_le_mul_of_nonneg_right hv hx]
  have zero : (∫ x, W x ∂μ) = 0 := by
    have eq := integral_map sym.measurable.aemeasurable
      (mw.stronglyMeasurable.aestronglyMeasurable (μ:=Measure.map σ μ))
    rw [sym.map_eq,integral_congr_ae odd,integral_neg] at eq
    linarith
  have bd : ∀ᵐ x ∂μ, W x ^ 2 * exp |W x| ≤ 16*v^2*exp (Y x) := by
    filter_upwards [pos,small] with x hx ax using phase_majorant hx hv ax
  have w : Integrable (fun x => W x ^ 2 * exp |W x|) μ := by
    have m : Measurable (fun x => W x ^ 2 * exp |W x|) :=
      (mw.pow_const 2).mul (Real.continuous_exp.measurable.comp (continuous_abs.measurable.comp mw))
    apply (hi.const_mul (16*v^2)).mono' m.aestronglyMeasurable
    filter_upwards [bd] with x hx
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨wi,zero,w,?_⟩
  apply (integral_mono_ae w (hi.const_mul (16*v^2)) bd).trans
  rw [integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left cap (sq_nonneg v)]

end OPAC038.Compact
