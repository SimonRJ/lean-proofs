import TailClosure

/-!
## A squared exponential moment for a series of absolute statistics

The geometric-derivative weights sum to one. The tangent inequality is
summed only where the exponential majorant converges. A nonnegative
density is allowed in order to use the unnormalised determinant law.
-/
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace OPAC038.Compact.Series

def w (j : ℕ) : ℝ := ((j:ℝ)+1)/2^(j+2)

theorem w_pos (j : ℕ) : 0 < w j := by unfold w;positivity

theorem w_sum : HasSum w 1 := by
  have a := hasSum_coe_mul_geometric_of_norm_lt_one
    (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have b := (a.add hasSum_geometric_two).div_const 4
  have e : (fun j : ℕ => (j*(1/2:ℝ)^j + (1/2:ℝ)^j)/4) = w := by
    funext j
    rw [w,div_pow,one_pow,pow_add]
    ring
  rw [e] at b
  norm_num at b
  exact b

theorem linear (x : ℝ) : |x| ≤ 2 * exp (x^2/8) := by
  linarith only [sq_nonneg (|x|-2),sq_abs x,add_one_le_exp (x^2/8)]

theorem tangent (x y : ℝ) :
    exp (y^2/8) * (1 + (|x|-y)*(y/4)) ≤ exp (x^2/8) := by
  have t : 1 + (|x|-y)*(y/4) ≤ exp (x^2/8 - y^2/8) := by
    linarith only [sq_nonneg (|x|-y),sq_abs x,add_one_le_exp (x^2/8 - y^2/8)]
  rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm] at t
  exact t

theorem abs_sum {x : ℕ → ℝ} (h : Summable (fun j => w j * exp ((x j)^2/8))) :
    Summable (fun j => w j * |x j|) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (w_pos j).le (abs_nonneg _)) _ (h.mul_left 2)
  intro j
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (linear _) (w_pos _).le

theorem jensen {x : ℕ → ℝ} (h : Summable (fun j => w j * exp ((x j)^2/8))) :
    exp ((∑' j, w j * |x j|)^2/8) ≤ ∑' j, w j * exp ((x j)^2/8) := by
  let y := ∑' j, w j * |x j|
  have e : HasSum (fun j => w j * exp (y^2/8) + (w j * |x j| - w j * y) *
      (y/4 * exp (y^2/8))) (exp (y^2/8)) := by
    have b : HasSum (fun j => w j * |x j|) y := (abs_sum h).hasSum
    simpa only [one_mul,sub_self,zero_mul,add_zero] using
      (w_sum.mul_right (exp (y^2/8))).add
        ((b.sub (w_sum.mul_right y)).mul_right (y/4 * exp (y^2/8)))
  change exp (y^2/8) ≤ _
  apply e.tsum_eq.ge.trans
  apply e.summable.tsum_le_tsum _ h
  intro j
  linarith only [mul_le_mul_of_nonneg_left (tangent (x j) y) (w_pos j).le]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} {X : ℕ → Ω → ℝ} {B : ℝ}

def Y (X : ℕ → Ω → ℝ) (x : Ω) := ∑' j, w j * |X j x|

theorem Y_measurable (hm : ∀ j, Measurable (X j)) : Measurable (Y X) := by
  let G : ℕ → Ω → ℝ≥0∞ := fun j x => ENNReal.ofReal (w j * |X j x|)
  have hg (j) : Measurable (G j) := by
    have h : Measurable fun x => |X j x| := by
      simp_rw [← Real.norm_eq_abs]
      exact (hm j).norm
    exact (measurable_const.mul h).ennreal_ofReal
  have eq : Y X = fun x => (∑' j, G j x).toReal := by
    funext x
    rw [Y,ENNReal.tsum_toReal_eq (fun j => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro j
    exact (ENNReal.toReal_ofReal (mul_nonneg (w_pos j).le (abs_nonneg _))).symm
  rw [eq]
  exact (Measurable.ennreal_tsum hg).ennreal_toReal

/-- Tonelli supplies an integrable, almost everywhere finite sum.
    This avoids relying on the default value of an infinite sum at a
    point of divergence. -/
theorem cost {F : ℕ → Ω → ℝ}
    (nn : ∀ j x, 0 ≤ F j x) (hi : ∀ j, Integrable (F j) μ)
    (hb : ∀ j, (∫ x, F j x ∂μ) ≤ w j * B) :
    (∀ᵐ x ∂μ, Summable (fun j => F j x)) ∧
    Integrable (fun x => ∑' j, F j x) μ ∧ (∫ x, ∑' j, F j x ∂μ) ≤ B := by
  let G : ℕ → Ω → ℝ≥0∞ := fun j x => ENNReal.ofReal (F j x)
  have hg (j) : AEMeasurable (G j) μ := (hi j).aemeasurable.ennreal_ofReal
  have hm := AEMeasurable.ennreal_tsum hg
  have pos (j) : 0 ≤ ∫ x, F j x ∂μ := integral_nonneg (nn j)
  have s := Summable.of_nonneg_of_le pos hb (w_sum.mul_right B).summable
  have eq (j) : (∫⁻ x, G j x ∂μ) = ENNReal.ofReal (∫ x, F j x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi j) (ae_of_all _ (nn j))).symm
  have fin : (∫⁻ x, ∑' j, G j x ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum hg]
    simp_rw [eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg pos s]
    exact ENNReal.ofReal_ne_top
  have term (x : Ω) (j : ℕ) : (G j x).toReal = F j x := ENNReal.toReal_ofReal (nn j x)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [ae_lt_top' hm fin] with x hx
    simpa only [term] using ENNReal.summable_toReal hx.ne
  · have a : (fun x => ∑' j, F j x) = fun x => (∑' j, G j x).toReal := by
      funext x
      rw [ENNReal.tsum_toReal_eq (fun j => ENNReal.ofReal_ne_top)]
      exact tsum_congr fun j => (term x j).symm
    rw [a]
    exact integrable_toReal_of_lintegral_ne_top hm fin
  · have sn : Summable (fun j => ∫ x, ‖F j x‖ ∂μ) := by
      simpa only [Real.norm_of_nonneg (nn _ _)] using s
    rw [← integral_tsum_of_summable_integral_norm hi sn]
    apply (s.tsum_le_tsum hb (w_sum.mul_right B).summable).trans
    rw [(w_sum.mul_right B).tsum_eq,one_mul]

theorem envelope
    (pos : ∀ x, 0 ≤ W x)
    (hi : ∀ j, Integrable (fun x => W x * exp ((X j x)^2/8)) μ)
    (hb : ∀ j, (∫ x, W x * exp ((X j x)^2/8) ∂μ) ≤ B) :
    (∀ᵐ x ∂μ, Summable (fun j => W x * (w j * exp ((X j x)^2/8)))) ∧
    Integrable (fun x => ∑' j, W x * (w j * exp ((X j x)^2/8))) μ ∧
    (∫ x, ∑' j, W x * (w j * exp ((X j x)^2/8)) ∂μ) ≤ B := by
  apply cost
  · exact fun j x => mul_nonneg (pos _) (mul_nonneg (w_pos _).le (exp_pos _).le)
  · intro j
    simp_rw [mul_left_comm (W _) (w j)]
    exact (hi j).const_mul _
  · intro j
    simp_rw [mul_left_comm (W _) (w j)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (w_pos _).le

theorem weighted
    (wm : Measurable W) (pos : ∀ x, 0 ≤ W x) (hm : ∀ j, Measurable (X j))
    (hi : ∀ j, Integrable (fun x => W x * exp ((X j x)^2/8)) μ)
    (hb : ∀ j, (∫ x, W x * exp ((X j x)^2/8) ∂μ) ≤ B) :
    Integrable (fun x => W x * exp ((Y X x)^2/8)) μ ∧
    (∫ x, W x * exp ((Y X x)^2/8) ∂μ) ≤ B := by
  obtain ⟨s,ht,le⟩ := envelope pos hi hb
  have dom : ∀ᵐ x ∂μ, W x * exp ((Y X x)^2/8) ≤
      ∑' j, W x * (w j * exp ((X j x)^2/8)) := by
    filter_upwards [s] with x hx
    rw [tsum_mul_left]
    by_cases h : W x = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left
        (jensen (x:=fun j => X j x) ((summable_mul_left_iff h).mp hx)) (pos _)
  have it : Integrable (fun x => W x * exp ((Y X x)^2/8)) μ := by
    have me : Measurable (fun x => W x * exp ((Y X x)^2/8)) :=
      wm.mul (((Y_measurable hm).pow_const (2:ℕ)).div_const 8).exp
    apply ht.mono' me.aestronglyMeasurable
    filter_upwards [dom] with x hx
    rwa [Real.norm_of_nonneg (mul_nonneg (pos _) (exp_pos _).le)]
  exact ⟨it,(integral_mono_ae it ht dom).trans le⟩

theorem moment (hm : ∀ j, Measurable (X j))
    (hi : ∀ j, Integrable (fun x => exp ((X j x)^2/8)) μ)
    (hb : ∀ j, (∫ x, exp ((X j x)^2/8) ∂μ) ≤ B) :
    (∀ᵐ x ∂μ, Summable (fun j => w j * |X j x|)) ∧
    Integrable (fun x => exp ((Y X x)^2/8)) μ ∧
    (∫ x, exp ((Y X x)^2/8) ∂μ) ≤ B := by
  have it (j) : Integrable (fun x => 1 * exp ((X j x)^2/8)) μ := by simpa using hi j
  have ib (j) : (∫ x, 1 * exp ((X j x)^2/8) ∂μ) ≤ B := by simpa using hb j
  have p (_x : Ω) : (0:ℝ) ≤ 1 := zero_le_one
  refine ⟨?_,by simpa only [one_mul] using weighted measurable_const p hm it ib⟩
  filter_upwards [(envelope p it ib).1] with x hx
  apply abs_sum (x:=fun j => X j x)
  simpa only [one_mul] using hx

end OPAC038.Compact.Series

