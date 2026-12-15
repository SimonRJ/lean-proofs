import QuantCrossA

/-! Uniform complex Taylor remainder on disks of arbitrary radius. -/
noncomputable section
open Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside

private theorem exp_quadratic {z : ℂ} {D : ℝ} (hz : ‖z‖ ≤ D) :
    ‖Complex.exp z - 1 - z‖ ≤ Real.exp D * D * D := by
  let F := fun t : ℂ => Complex.exp t - 1 - t
  have d : ∀ x ∈ closedBall (0:ℂ) D, HasDerivWithinAt F (Complex.exp x - 1)
      (closedBall 0 D) x := fun x _ =>
    (((Complex.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x)).hasDerivWithinAt
  have h : ∀ x ∈ closedBall (0:ℂ) D, ‖Complex.exp x - 1‖ ≤ Real.exp D * D := by
    intro x hx
    exact Coupled.FiniteSource.exp_delta (by simpa [mem_closedBall] using hx)
  have dp := (norm_nonneg _).trans hz
  have p := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le d h (convex_closedBall _ _)
    (mem_closedBall_self dp) (show z ∈ closedBall (0:ℂ) D by simpa [mem_closedBall] using hz)
  have g : F 0 = 0 := by simp [F]
  rw [g,sub_zero,sub_zero] at p
  exact p.trans (mul_le_mul_of_nonneg_left hz (by positivity))

theorem scalar_exp_taylor (z : ℂ) :
    ‖Complex.exp z - 1 - (z + z^2/2)‖ ≤ ‖z‖^3 * Real.exp ‖z‖ := by
  let F := fun t : ℂ => Complex.exp t - 1 - (t + t^2/2)
  have d : ∀ x ∈ closedBall (0:ℂ) ‖z‖, HasDerivWithinAt F (Complex.exp x - 1 - x)
      (closedBall 0 ‖z‖) x := by
    intro x _
    have v := (hasDerivAt_id' x)
    have p := ((Complex.hasDerivAt_exp x).sub_const 1).sub (v.add ((v.pow 2).div_const 2))
    apply (p.congr_deriv ?_).hasDerivWithinAt
    norm_num
    <;> ring
  have h : ∀ x ∈ closedBall (0:ℂ) ‖z‖,
      ‖Complex.exp x - 1 - x‖ ≤ Real.exp ‖z‖ * ‖z‖ * ‖z‖ := by
    intro x hx
    exact exp_quadratic (by simpa [mem_closedBall] using hx)
  have p := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le d h (convex_closedBall _ _)
    (mem_closedBall_self (norm_nonneg z)) (show z ∈ closedBall (0:ℂ) ‖z‖ by simp [mem_closedBall])
  have g : F 0 = 0 := by simp [F]
  rw [g,sub_zero,sub_zero] at p
  exact p.trans_eq (by ring)

#print axioms scalar_exp_taylor
end OPAC038.Torus.Iterated.Fitted.Outside

