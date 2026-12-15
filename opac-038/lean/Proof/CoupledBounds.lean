import TransportDisk
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The actual logarithmic term in the coupled transport map
-/
noncomputable section
open Filter Topology MeasureTheory Metric
open OPAC038.TransportFix
namespace OPAC038.Coupled

theorem log_lip {x y : ℂ} (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    ‖Complex.log (1+x) - Complex.log (1+y)‖ ≤ 2 * ‖x-y‖ := by
  have lower (z : ℂ) (hz : ‖z‖ ≤ 1/8) : 7/8 ≤ ‖1+z‖ := by
    have t := norm_sub_norm_le (1 : ℂ) (-z)
    rw [sub_neg_eq_add,norm_neg,norm_one] at t
    linarith
  have ny : 1+y ≠ 0 := norm_pos_iff.mp (by linarith [lower y hy])
  have nx : 1+x ≠ 0 := norm_pos_iff.mp (by linarith [lower x hx])
  have hb : ‖(x-y)/(1+y)‖ ≤ ‖x-y‖ * (8/7) := by
    rw [norm_div]
    exact (div_le_div₀ (norm_nonneg _) le_rfl (by norm_num : (0:ℝ)<7/8)
      (lower y hy)).trans_eq (by ring)
  have hs : ‖(x-y)/(1+y)‖ ≤ 1/2 := by linarith [norm_sub_le x y]
  let w := Complex.log (1+x) - Complex.log (1+y)
  have wsmall : ‖w‖ ≤ 1 := by
    have bx := Complex.norm_log_one_add_half_le_self (show ‖x‖ ≤ 1/2 by linarith)
    have by' := Complex.norm_log_one_add_half_le_self (show ‖y‖ ≤ 1/2 by linarith)
    unfold w
    linarith [norm_sub_le (Complex.log (1+x)) (Complex.log (1+y))]
  have wi := abs_le.mp ((Complex.abs_im_le_norm w).trans wsmall)
  have he : Complex.log (1 + (x-y)/(1+y)) = w := by
    have eq : 1 + (x-y)/(1+y) = Complex.exp w := by
      unfold w
      rw [Complex.exp_sub,Complex.exp_log nx,Complex.exp_log ny]
      field_simp
    rw [eq,Complex.log_exp (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])]
  have h := Complex.norm_log_one_add_half_le_self hs
  rw [he] at h
  change ‖w‖ ≤ _
  linarith [norm_nonneg (x-y)]

def J (ν : Measure ℂ) (u : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∫ y, Complex.log (1 + dd u x y) ∂ν

variable {R : ℝ} {ν : Measure ℂ} [IsProbabilityMeasure ν]

def Holo (R : ℝ) (u : ℂ → ℂ) := DiffContOnCl ℂ u (ball 0 (16*R))

theorem dd_small {u : ℂ → ℂ} (hr : 1 ≤ R) (hu : Holo R u)
    (ub : ∀ z, ‖z‖ ≤ 16*R → ‖u z‖ ≤ 1/8)
    {x y : ℂ} (hx : ‖x‖ ≤ 16*R) (hy : ‖y‖ ≤ R) :
    ‖dd u x y‖ ≤ 1/8 := by
  refine (dd_disk (show R < 16*R by linarith) (by linarith) hu ub hy hx).trans ?_
  rw [div_le_iff₀ (by linarith : (0:ℝ) < 16*R-R)]
  linarith

theorem log_integrable {u : ℂ → ℂ} (hr : 1 ≤ R)
    (supp : ∀ᵐ y ∂ν, ‖y‖ ≤ R) (hu : Holo R u)
    (ub : ∀ z, ‖z‖ ≤ 16*R → ‖u z‖ ≤ 1/8)
    {x : ℂ} (hx : ‖x‖ ≤ 16*R) :
    Integrable (fun y => Complex.log (1+dd u x y)) ν := by
  have hd := dd_integrable (by linarith : R < 16*R) supp hu x
  have bm : AEStronglyMeasurable (fun y => Complex.log (1+dd u x y)) ν :=
    (measurable_const.aemeasurable.add hd.aemeasurable).clog.aestronglyMeasurable
  apply Integrable.mono' (integrable_const (1:ℝ)) bm
  filter_upwards [supp] with y hy
  have h := dd_small hr hu ub hx hy
  have a := Complex.norm_log_one_add_half_le_self (show ‖dd u x y‖ ≤ 1/2 by linarith)
  linarith

theorem J_lip {u v : ℂ → ℂ} (hr : 1 ≤ R)
    (supp : ∀ᵐ y ∂ν, ‖y‖ ≤ R) (hu : Holo R u) (hv : Holo R v)
    (ub : ∀ z, ‖z‖ ≤ 16*R → ‖u z‖ ≤ 1/8)
    (vb : ∀ z, ‖z‖ ≤ 16*R → ‖v z‖ ≤ 1/8)
    {D : ℝ} (hD : 0 ≤ D) (db : ∀ z, ‖z‖ ≤ 16*R → ‖u z - v z‖ ≤ D)
    {x : ℂ} (hx : ‖x‖ ≤ 16*R) :
    ‖J ν u x - J ν v x‖ ≤ 4 * D / 15 := by
  have a : ∀ᵐ y ∂ν, ‖Complex.log (1+dd u x y) - Complex.log (1+dd v x y)‖ ≤ 4 * D / 15 := by
    filter_upwards [supp] with y hy
    refine (log_lip (dd_small hr hu ub hx hy) (dd_small hr hv vb hx hy)).trans ?_
    have k : y ∈ ball (0:ℂ) (16*R) := by rw [mem_ball,dist_zero_right]; linarith
    have m := dd_disk (show R < 16*R by linarith) (by linarith)
      (DiffContOnCl.sub hu hv) (D:=D) db hy hx
    rw [dd_sub (DiffContOnCl.differentiableAt hu isOpen_ball k)
      (DiffContOnCl.differentiableAt hv isOpen_ball k)] at m
    have h := m.trans (div_le_div₀ (by positivity) le_rfl (by norm_num : (0:ℝ)<15) (by linarith))
    linarith
  unfold J
  rw [← integral_sub (log_integrable hr supp hu ub hx) (log_integrable hr supp hv vb hx)]
  simpa using norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun y => Complex.log (1+dd u x y) - Complex.log (1+dd v x y)) a

theorem dd_holo {b : ℝ} {u : ℂ → ℂ} (hu : DiffContOnCl ℂ u (ball 0 b))
    {y : ℂ} (hy : ‖y‖ < b) :
    DiffContOnCl ℂ (fun x => dd u x y) (ball 0 b) := by
  have hyb : y ∈ ball (0 : ℂ) b := by simpa [mem_ball] using hy
  simp_rw [dd_dslope]
  exact DiffContOnCl.mk_ball
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hyb)).mpr hu.differentiableOn)
    ((continuousOn_dslope (closedBall_mem_nhds_of_mem hyb)).mpr
      ⟨hu.continuousOn_ball,hu.differentiableAt isOpen_ball hyb⟩)

theorem J_holo {u : ℂ → ℂ} (hr : 1 ≤ R)
    (supp : ∀ᵐ y ∂ν, ‖y‖ ≤ R) (hu : Holo R u)
    (ub : ∀ z, ‖z‖ ≤ 16*R → ‖u z‖ ≤ 1/8) : Holo R (J ν u) := by
  let f (y x : ℂ) := Complex.log (1+dd u x y)
  have hol (y : ℂ) (hy : ‖y‖ ≤ R) : Holo R (f y) := by
    have hd := (dd_holo hu (show ‖y‖ < 16*R by linarith)).const_add 1
    have a (x : ℂ) (hx : ‖x‖ ≤ 16*R) : DifferentiableAt ℂ Complex.log (1+dd u x y) := by
      apply Complex.differentiableAt_log
      exact Complex.mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt
        (dd_small hr hu ub hx hy) (by norm_num))
    refine DiffContOnCl.mk_ball ?_ ?_
    · intro x hx
      have k : ‖x‖ < 16*R := by simpa [mem_ball] using hx
      exact ((a x k.le).comp x (hd.differentiableAt isOpen_ball hx)).differentiableWithinAt
    · intro x hx
      have k : ‖x‖ ≤ 16*R := by simpa [mem_closedBall] using hx
      exact (a x k).continuousAt.comp_continuousWithinAt_of_eq (hd.continuousOn_ball x hx) rfl
  have fb (y : ℂ) (hy : ‖y‖ ≤ R) (x : ℂ) (hx : ‖x‖ ≤ 16*R) : ‖f y x‖ ≤ 1 := by
    have h := dd_small hr hu ub hx hy
    unfold f
    linarith [Complex.norm_log_one_add_half_le_self (show ‖dd u x y‖ ≤ 1/2 by linarith)]
  have fi (x : ℂ) (hx : ‖x‖ ≤ 16*R) : Integrable (fun y => f y x) ν :=
    log_integrable hr supp hu ub hx
  refine DiffContOnCl.mk_ball ?_ ?_
  · intro x hx
    have h : ‖x‖ < 16*R := by simpa [mem_ball] using hx
    have near : ∀ᶠ w in 𝓝[≠] x, ‖w‖ ≤ 16*R :=
      (eventually_nhdsWithin_of_eventually_nhds
        (closedBall_mem_nhds_of_mem hx : closedBall 0 (16*R) ∈ 𝓝 x) :
        ∀ᶠ w in 𝓝[≠] x, w ∈ closedBall 0 (16*R)).mono
          (fun w hw => by simpa [mem_closedBall] using hw)
    have a : Tendsto (fun w => ∫ y, slope (f y) x w ∂ν) (𝓝[≠] x)
        (𝓝 (∫ y, deriv (f y) x ∂ν)) := by
      apply tendsto_integral_filter_of_dominated_convergence
        (fun _ => 2 * 1 / (16*R-‖x‖))
      · filter_upwards [near] with w hw
        simp only [slope_def_module,smul_eq_mul]
        exact (((fi w hw).sub (fi x h.le)).const_mul _).aestronglyMeasurable
      · filter_upwards [near,self_mem_nhdsWithin] with w hw hne
        filter_upwards [supp] with y hy
        have b := dd_disk h (norm_nonneg _) (hol y hy) (fb y hy) (y:=x) le_rfl hw
        rw [dd_dslope,dslope_of_ne _ (show w ≠ x from hne)] at b
        exact b
      · exact integrable_const _
      · filter_upwards [supp] with y hy
        exact hasDerivAt_iff_tendsto_slope.mp
          (DiffContOnCl.differentiableAt (hol y hy) isOpen_ball hx).hasDerivAt
    have d : HasDerivAt (J ν u) (∫ y, deriv (f y) x ∂ν) x := by
      apply hasDerivAt_iff_tendsto_slope.mpr
      refine a.congr' ?_
      filter_upwards [near] with w hw
      simp only [slope_def_module,smul_eq_mul]
      rw [integral_const_mul,integral_sub (fi w hw) (fi x h.le)]
      rfl
    exact d.differentiableAt.differentiableWithinAt
  · intro x hx
    change Tendsto (fun w => ∫ y, f y w ∂ν) (𝓝[closedBall 0 (16*R)] x)
      (𝓝 (∫ y, f y x ∂ν))
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (fi w (by simpa [mem_closedBall] using hw)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with w hw
      filter_upwards [supp] with y hy
      exact fb y hy w (by simpa [mem_closedBall] using hw)
    · exact integrable_const _
    · filter_upwards [supp] with y hy
      exact DiffContOnCl.continuousOn_ball (hol y hy) x hx


theorem J_zero (ν : Measure ℂ) (x : ℂ) : J ν (fun _ => 0) x = 0 := by
  have hz (y : ℂ) : dd (fun _ => 0) x y = 0 := by unfold dd; split <;> simp
  simp [J,hz]

/-- Uniform quadratic error in replacing the exact logarithmic functional
    by its first divided difference. -/
theorem J_remainder {u : ℂ → ℂ} (hr : 1 ≤ R)
    (supp : ∀ᵐ y ∂ν, ‖y‖ ≤ R) (hu : Holo R u) {D : ℝ}
    (small : D ≤ 1/8) (ub : ∀ z, ‖z‖ ≤ 16*R → ‖u z‖ ≤ D)
    {x : ℂ} (hx : ‖x‖ ≤ 16*R) :
    ‖J ν u x - average ν u x‖ ≤ (2*D/15)^2 := by
  have hr' : R < 16*R := by linarith
  have hd : 0 ≤ D := (norm_nonneg _).trans (ub x hx)
  have hu' := fun z hz => (ub z hz).trans small
  have ha : ∀ᵐ y ∂ν, ‖Complex.log (1+dd u x y) - dd u x y‖ ≤ (2*D/15)^2 := by
    filter_upwards [supp] with y hy
    have hf := dd_small hr hu hu' hx hy
    have h := dd_disk hr' (by linarith) hu ub hy hx
    have q := h.trans (div_le_div₀ (by positivity) le_rfl (by norm_num : (0:ℝ)<15) (by linarith))
    have k : (1 - ‖dd u x y‖)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0 < 1 - ‖dd u x y‖)]
      linarith
    refine (Complex.norm_log_one_add_sub_self_le (show ‖dd u x y‖ < 1 by linarith)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left k (sq_nonneg ‖dd u x y‖),
      pow_le_pow_left₀ (norm_nonneg _) q 2]
  unfold J average
  rw [← integral_sub (log_integrable hr supp hu hu' hx) (dd_integrable hr' supp hu x)]
  simpa using norm_integral_le_of_norm_le_const (μ:=ν)
    (f := fun y => Complex.log (1+dd u x y) - dd u x y) ha

#print axioms J_remainder
#print axioms log_lip
#print axioms J_lip
#print axioms J_holo
end OPAC038.Coupled
