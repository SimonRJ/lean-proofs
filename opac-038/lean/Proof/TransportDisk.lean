import TransportFix
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphic divided differences for the transport

For functions holomorphic inside a disk and continuous up to its boundary,
maximum modulus controls the closed-disk norms of D_y and H. This yields
a quantitative estimate for the inverse of the linearised Picard operator.
The residual bound of the nonlinear equation is a separate hypothesis.
-/

noncomputable section
open Filter Topology MeasureTheory Metric Bornology
namespace OPAC038.TransportFix

theorem dd_dslope (u : ℂ → ℂ) (x y : ℂ) : dd u x y = dslope u y x := by
  by_cases h : x=y
  · subst x; rw [dd, if_pos rfl, dslope_same]
  · rw [dd, if_neg h, dslope_of_ne _ h, slope_def_module, smul_eq_mul,div_eq_inv_mul]

theorem quad_holo (a : ℂ) : Differentiable ℂ (quadratic a) := by
  intro x
  have d := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).add_const 2).const_mul a
  unfold quadratic
  simp only [pow_two]
  exact d.differentiableAt

theorem dd_boundary {b R D : ℝ} (hb : R < b)
    (u : ℂ → ℂ) (h : ∀ z : ℂ, ‖z‖ ≤ b → ‖u z‖ ≤ D)
    {y z : ℂ} (hy : ‖y‖ ≤ R) (hz : ‖z‖ = b) :
    ‖dd u z y‖ ≤ 2 * D / (b-R) := by
  have sep : b-R ≤ ‖z-y‖ := by linarith only [norm_sub_norm_le z y,hz,hy]
  have ne : z ≠ y := fun he => by rw [he] at hz; linarith
  rw [dd, if_neg ne, norm_div]
  have bnd : ‖u z - u y‖ ≤ 2 * D := by
    linarith only [norm_sub_le (u z) (u y),h z hz.le,h y (hy.trans hb.le)]
  exact div_le_div₀ (by linarith [norm_nonneg (u z),h z hz.le]) bnd (by linarith) sep

theorem dd_symm (u : ℂ → ℂ) (x y : ℂ) : dd u x y = dd u y x := by
  by_cases h : x=y
  · subst x; rfl
  rw [dd,dd,if_neg h,if_neg (Ne.symm h),← neg_div_neg_eq,neg_sub,neg_sub]

theorem dd_sub {u v : ℂ → ℂ} {x y : ℂ}
    (hu : DifferentiableAt ℂ u y) (hv : DifferentiableAt ℂ v y) :
    dd (u-v) x y = dd u x y - dd v x y := by
  by_cases h : x=y
  · subst x
    simp only [dd,if_pos rfl]
    exact deriv_sub hu hv
  simp only [dd,if_neg h,Pi.sub_apply]
  rw [← sub_div]
  congr 1
  ring

/-- A boundedly supported probability only samples interior points.
    The outer variable x can even be on the boundary of the larger disk. -/
theorem dd_integrable {ν : Measure ℂ} [IsProbabilityMeasure ν] {R b : ℝ}
    (hr : R < b) (supp : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    {u : ℂ → ℂ} (hu : DiffContOnCl ℂ u (ball 0 b)) (x : ℂ) :
    Integrable (fun y => dd u x y) ν := by
  have eq : (fun y => dd u x y) = dslope u x := by
    funext y
    rw [dd_symm,dd_dslope]
  rw [eq]
  have hs : ∀ᵐ y ∂ν, y ∈ closedBall (0 : ℂ) R := by simpa [mem_closedBall] using supp
  rw [← Measure.restrict_eq_self_of_ae_mem hs]
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
  intro y hy
  have h := hu.differentiableAt isOpen_ball (closedBall_subset_ball hr hy)
  by_cases he : y = x
  · subst x
    exact (continuousAt_dslope_same.mpr h).continuousWithinAt
  exact ((continuousAt_dslope_of_ne he).mpr h.continuousAt).continuousWithinAt

section Disk

/-- The full disk estimate, including the diagonal, with y in the
    smaller support disk and x anywhere in the closed outer disk. -/
theorem dd_disk {b R D : ℝ} (hb : R < b) (hr : 0 ≤ R)
    {u : ℂ → ℂ} (hu : DiffContOnCl ℂ u (ball 0 b))
    (h : ∀ z : ℂ, ‖z‖ ≤ b → ‖u z‖ ≤ D)
    {y x : ℂ} (hy : ‖y‖ ≤ R) (hx : ‖x‖ ≤ b) :
    ‖dd u x y‖ ≤ 2 * D / (b-R) := by
  have hp : 0 < b := hr.trans_lt hb
  have hyb : y ∈ ball (0 : ℂ) b := by simpa [mem_ball] using hy.trans_lt hb
  have hd : DiffContOnCl ℂ (dslope u y) (ball 0 b) :=
    DiffContOnCl.mk_ball
      ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hyb)).mpr hu.differentiableOn)
      ((continuousOn_dslope (closedBall_mem_nhds_of_mem hyb)).mpr
        ⟨hu.continuousOn_ball,hu.differentiableAt isOpen_ball hyb⟩)
  obtain ⟨z,hz,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball ⟨y,hyb⟩ hd
  rw [frontier_ball _ hp.ne',mem_sphere,dist_zero_right] at hz
  rw [closure_ball _ hp.ne'] at hm
  have hx' : x ∈ closedBall (0:ℂ) b := by simpa [mem_closedBall] using hx
  have ht : ‖dslope u y x‖ ≤ ‖dslope u y z‖ := (hm hx').out
  rw [← dd_dslope,← dd_dslope] at ht
  exact ht.trans (dd_boundary hb u h hy hz)

/-- H is the regularised difference quotient at zero. -/
theorem H_disk {b D : ℝ} (hb : 0 < b) {u : ℂ → ℂ}
    (hu : DiffContOnCl ℂ u (ball 0 b))
    (h : ∀ z : ℂ, ‖z‖ ≤ b → ‖u z‖ ≤ D)
    {x : ℂ} (hx : ‖x‖ ≤ b) :
    ‖dd u x 0‖ ≤ 2 * D / b := by
  simpa using dd_disk hb le_rfl hu h (y := 0) (by simp) hx


/-- The zero-mean projection loses at most a further factor of two. -/
theorem projected_H_disk {b D : ℝ} (hb : 0 < b) {u : ℂ → ℂ}
    (hu : DiffContOnCl ℂ u (ball 0 b))
    (h : ∀ z : ℂ, ‖z‖ ≤ b → ‖u z‖ ≤ D)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (supp : ∀ᵐ y ∂ν, ‖y‖ ≤ b)
    {x : ℂ} (hx : ‖x‖ ≤ b) :
    ‖dd u x 0 - (∫ y, dd u y 0 ∂ν)‖ ≤ 4 * D / b := by
  have q : ‖∫ y, dd u y 0 ∂ν‖ ≤ 2 * D / b := by
    have ha : ∀ᵐ y ∂ν, ‖dd u y 0‖ ≤ 2 * D / b := supp.mono (fun _ hy => H_disk hb hu h hy)
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => dd u y 0) ha
  exact (norm_sub_le _ _).trans ((add_le_add (H_disk hb hu h hx) q).trans_eq (by ring))

/-- Sharp leading Picard solution with explicit inverse estimate on the
    whole closed disk. Only the boundary residual and analyticity are needed. -/
theorem inverse_disk (ν : Measure ℂ) [IsProbabilityMeasure ν] (a : ℂ)
    {R ε : ℝ} (hr : 1 ≤ R) (supp : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    {u : ℂ → ℂ} (hu : DiffContOnCl ℂ u (ball 0 (16*R)))
    (res : ∀ z : ℂ, ‖z‖ = 16*R → ‖u z - picard ν u z - a*z^2‖ ≤ ε)
    {x : ℂ} (hx : ‖x‖ ≤ 16*R) :
    29 * ‖u x - quadratic a x‖ ≤ 30 * ε := by
  have hR : 0 < 16*R := by linarith
  have hb : R < 16*R := by linarith
  have hv : DiffContOnCl ℂ (u - quadratic a) (ball 0 (16*R)) :=
    hu.sub (quad_holo a).diffContOnCl
  obtain ⟨z,hz,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball ⟨_,mem_ball_self hR⟩ hv
  rw [frontier_ball _ hR.ne',mem_sphere,dist_zero_right] at hz
  rw [closure_ball _ hR.ne'] at hm
  have mx (w : ℂ) (hw : ‖w‖ ≤ 16*R) : ‖(u - quadratic a) w‖ ≤ ‖u z - quadratic a z‖ :=
    (hm (show w ∈ closedBall (0:ℂ) (16*R) by simpa [mem_closedBall] using hw)).out
  have hν : Integrable (fun y : ℂ => y) ν := by
    have hs : ∀ᵐ y ∂ν, y ∈ closedBall (0 : ℂ) R := by simpa [mem_closedBall] using supp
    rw [← Measure.restrict_eq_self_of_ae_mem hs]
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) continuousOn_id
  refine (mul_le_mul_of_nonneg_left (mx x hx) (by norm_num : (0:ℝ) ≤ 29)).trans ?_
  apply inverse_estimate ν hν a z u ε (by linarith) (res z hz) (fun w _ => dd_integrable hb supp hu w)
  intro w hw
  have bw : ‖w‖ ≤ 16*R := by rcases hw with rfl|rfl; exact hz.le; simpa using hR.le
  filter_upwards [supp] with y hy
  have hyb : y ∈ ball (0 : ℂ) (16*R) := by simpa [mem_ball] using hy.trans_lt hb
  have t := dd_disk hb (by linarith) hv mx hy bw
  rw [dd_sub (hu.differentiableAt isOpen_ball hyb) (quad_holo a y)] at t
  exact t.trans (div_le_div₀ (by positivity) le_rfl (by norm_num) (by linarith))

end Disk

#print axioms dd_disk
#print axioms H_disk
#print axioms projected_H_disk
#print axioms inverse_disk
end OPAC038.TransportFix
