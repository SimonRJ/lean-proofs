import CompactSquare
import CompactSeries

/-!
# Centred clipped power sums under the compact Vandermonde law

The base measure is finite, nonzero and atomless. The rank can be any
positive integer. The statistic of index j uses the power j+1.
-/

noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Compact.Powers
open Ensemble ExpTilt

variable {μ : Measure ℝ} {r n : ℕ} {D R : ℝ}

/-- The squared Vandermonde law relative to the product of the base measures. -/
def law (μ : Measure ℝ) (r : ℕ) :=
  (pm μ r).withDensity (fun x => ENNReal.ofReal (delta x ^ 2 / Z μ r))

theorem law_probability [IsFiniteMeasure μ] [NoAtoms μ] (p : μ ≠ 0)
    (d : 0 ≤ D) (hs : ∀ᵐ x ∂μ, |x| ≤ D) (n : ℕ) :
    IsProbabilityMeasure (law μ (n+1)) := by
  have z := mass_pos p d hs n
  obtain ⟨B,_⟩ := density p d hs n
  have hi : Integrable (fun x => delta x ^ 2 / Z μ (n+1)) (pm μ (n+1)) :=
    (box_integrable B (delta_cont.pow 2)).div_const _
  have h : 0 ≤ᵐ[pm μ (n+1)] (fun x => delta x ^ 2 / Z μ (n+1)) :=
    ae_of_all _ fun _ => div_nonneg (sq_nonneg _) z.le
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi h,integral_div]
  change ENNReal.ofReal (Z μ (n+1) / Z μ (n+1)) = 1
  rw [div_self z.ne',ENNReal.ofReal_one]

theorem law_integral (z : 0 < Z μ r) (g : (Fin r → ℝ) → ℝ) :
    (∫ x, g x ∂law μ r) = (∫ x, delta x ^ 2 * g x ∂pm μ r) / Z μ r := by
  have m := ((delta_cont (r:=r)).pow 2).div_const (Z μ r)
  rw [law,integral_withDensity_eq_integral_toReal_smul m.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,div_mul_eq_mul_div]

theorem law_integrable (z : 0 < Z μ r) {g : (Fin r → ℝ) → ℝ}
    (h : Integrable (fun x => delta x ^ 2 * g x) (pm μ r)) :
    Integrable g (law μ r) := by
  have m := ((delta_cont (r:=r)).pow 2).div_const (Z μ r)
  rw [law,integrable_withDensity_iff_integrable_smul' m.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply (h.div_const (Z μ r)).congr
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,div_mul_eq_mul_div]

def clip (R x : ℝ) := max (-R) (min R x)
def clippedPower (R : ℝ) (j : ℕ) (x : ℝ) := clip R x ^ (j+1)
def slope (R : ℝ) (j : ℕ) := ((j:ℝ)+1)*R^j

theorem clip_limit (rp : 0 < R) (x : ℝ) : |clip R x| ≤ R := by
  rw [clip,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_change (R x y : ℝ) : |clip R x - clip R y| ≤ |x-y| := by
  have t := OPAC038.Clipped.min_change (show |R-R| ≤ |x-y| by simp)
    (show |x-y| ≤ |x-y| from le_rfl)
  obtain ⟨a,b⟩ := abs_le.mp t
  rw [clip,clip,abs_le]
  rcases le_total (-R) (min R x) with h|h <;> rcases le_total (-R) (min R y) with k|k <;>
    simp only [max_eq_left,max_eq_right,h,k] <;> constructor <;> linarith [abs_nonneg (x-y)]

theorem power_cont (R : ℝ) (j : ℕ) : Continuous (clippedPower R j) :=
  (continuous_const.max (continuous_const.min continuous_id')).pow _

theorem power_change (rp : 0 < R) (j : ℕ) (x y : ℝ) :
    |clippedPower R j x - clippedPower R j y| ≤ slope R j * |x-y| := by
  unfold clippedPower slope
  induction j with
  | zero => simpa using clip_change R x y
  | succ j ih =>
    rw [show clip R x ^ (j+1+1) - clip R y ^ (j+1+1) =
      clip R x ^ (j+1)*(clip R x-clip R y) +
      (clip R x ^ (j+1) - clip R y ^ (j+1))*clip R y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_pow,Nat.cast_succ]
    apply (add_le_add
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (clip_limit rp x) _)
        (clip_change R x y) (abs_nonneg _) (by positivity))
      (mul_le_mul ih (clip_limit rp y) (abs_nonneg _) (by positivity))).trans
    exact le_of_eq (by ring)

def clipped (μ : Measure ℝ) (r : ℕ) (R : ℝ) (x : Fin r → ℝ) :=
  ∑' j : ℕ, |S (clippedPower R j) x - average μ r (clippedPower R j)| / (2*R)^(j+1)

/-- The centring constant in the statistic agrees with its actual expectation. -/
theorem law_average (z : 0 < Z μ r) (f : ℝ → ℝ) :
    (∫ x, S f x ∂law μ r) = average μ r f := by
  rw [law_integral z,average]
  simp_rw [mul_comm (delta _ ^ 2)]

theorem obs_limit (rp : 0 < R) (j : ℕ) (x : Fin r → ℝ) :
    |S (clippedPower R j) x| ≤ (r:ℝ)*R^(j+1) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have b := sum_le_sum (s:=univ) (fun i _ =>
    pow_le_pow_left₀ (abs_nonneg _) (clip_limit rp (x i)) (j+1))
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,clippedPower,abs_pow] using b

theorem average_limit [IsProbabilityMeasure (law μ r)]
    (z : 0 < Z μ r) (rp : 0 < R) (j : ℕ) :
    |average μ r (clippedPower R j)| ≤ (r:ℝ)*R^(j+1) := by
  rw [← law_average z,← Real.norm_eq_abs]
  have b : ∀ᵐ x ∂law μ r, ‖S (clippedPower R j) x‖ ≤ (r:ℝ)*R^(j+1) :=
    ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact obs_limit rp j x
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const b

theorem clipped_major [IsProbabilityMeasure (law μ r)]
    (z : 0 < Z μ r) (rp : 0 < R) (j : ℕ) (x : Fin r → ℝ) :
    |S (clippedPower R j) x - average μ r (clippedPower R j)| / (2*R)^(j+1) ≤
      (r:ℝ)*(1/2:ℝ)^j := by
  rw [div_le_iff₀ (by positivity)]
  apply (abs_sub _ _).trans
  apply (add_le_add (obs_limit rp j x) (average_limit z rp j)).trans
  rw [mul_pow,pow_succ (2:ℝ) j,div_pow,one_pow]
  exact le_of_eq (by field_simp; ring)

/-- This series converges at every configuration, including those of zero density. -/
theorem clipped_summable [IsProbabilityMeasure (law μ r)] (z : 0 < Z μ r)
    (rp : 0 < R) (x : Fin r → ℝ) :
    Summable (fun j : ℕ =>
      |S (clippedPower R j) x - average μ r (clippedPower R j)| / (2*R)^(j+1)) := by
  have b := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (r:ℝ)
  exact .of_nonneg_of_le (fun _ => by positivity) (fun j => clipped_major z rp j x) b

theorem clipped_cont [IsProbabilityMeasure (law μ r)] (z : 0 < Z μ r) (rp : 0 < R) :
    Continuous (clipped μ r R) := by
  have b := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (r:ℝ)
  unfold clipped
  refine continuous_tsum (fun j => ?_) b (fun j x => ?_)
  · exact ((obs_cont (power_cont R j)).sub continuous_const).abs.div_const _
  · rw [Real.norm_of_nonneg (by positivity)]
    exact clipped_major z rp j x

def clippedStandard (μ : Measure ℝ) (r : ℕ) (R : ℝ) (j : ℕ) :=
  standard μ r (clippedPower R j) (slope R j) (3*R)

theorem clippedStandard_cont (μ : Measure ℝ) (r : ℕ) (R : ℝ) (j : ℕ) :
    Continuous (clippedStandard μ r R j) :=
  standard_cont μ r (power_cont R j) _ _

/-- The weights sum to one and the unstandardised series has scale six. -/
theorem clipped_eq (μ : Measure ℝ) (r : ℕ) (r0 : 0 < R) (x : Fin r → ℝ) :
    clipped μ r R x = 6 * Series.Y (clippedStandard μ r R) x := by
  rw [clipped,Series.Y,← tsum_mul_left]
  apply tsum_congr
  intro j
  have b : 0 < slope R j * (3*R) := by unfold slope;positivity
  rw [clippedStandard,standard,abs_div,abs_of_pos b,Series.w,slope,
    mul_pow,pow_succ R j,pow_succ (2:ℝ) j,pow_succ (2:ℝ) (j+1),pow_succ (2:ℝ) j]
  field_simp
  ring

theorem clipped_measurable (μ : Measure ℝ) (r : ℕ) (r0 : 0 < R) :
    Measurable (clipped μ r R) := by
  rw [funext (clipped_eq μ r r0)]
  exact measurable_const.mul (Series.Y_measurable (fun j =>
    (clippedStandard_cont μ r R j).measurable))

theorem clipped_moment [IsFiniteMeasure μ] [NoAtoms μ]
    (p : μ ≠ 0) (r0 : 0 < R) (hs : ∀ᵐ x ∂μ, |x| ≤ 3*R) (n : ℕ) :
    Integrable (fun x => exp ((clipped μ (n+1) R x)^2/288)) (law μ (n+1)) ∧
    (∫ x, exp ((clipped μ (n+1) R x)^2/288) ∂law μ (n+1)) ≤ 30 := by
  have d : 0 < 3*R := by positivity
  have z := mass_pos p d.le hs n
  obtain ⟨B,_⟩ := density p d.le hs n
  let X := clippedStandard μ (n+1) R
  have cc (j : ℕ) : Continuous (X j) := clippedStandard_cont _ _ _ _
  have hi (j : ℕ) : Integrable (fun x => exp ((X j x)^2/8)) (law μ (n+1)) := by
    apply law_integrable z
    exact box_integrable B ((delta_cont.pow 2).mul (((cc j).pow 2).div_const 8).rexp)
  have hb (j : ℕ) : (∫ x, exp ((X j x)^2/8) ∂law μ (n+1)) ≤ 30 := by
    rw [law_integral z]
    exact square_moment p d hs n (power_cont R j) (power_change r0 j) (by unfold slope;positivity)
  have t (x : Fin (n+1) → ℝ) : (clipped μ (n+1) R x)^2/288 = (Series.Y X x)^2/8 := by
    rw [clipped_eq μ _ r0]
    unfold X
    ring
  simp_rw [t]
  exact (Series.moment (fun i => (cc i).measurable) hi hb).2

end OPAC038.Compact.Powers

