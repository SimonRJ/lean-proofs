import CoupledMap

/-!
# Sharp quadratic Picard correction for the exact nonlinear equation
The residual of the fixed point is derived from the cubic approximation
of one uncomposed gradient. All quantities use the exact logarithm.
-/

noncomputable section
open Filter Topology MeasureTheory Metric
open OPAC038.TransportFix
namespace OPAC038.Coupled

variable {R D E : ℝ} {ν : Measure ℂ} [IsProbabilityMeasure ν]
  {u G : ℂ → ℂ} {c : ℂ}

theorem cube_lip {x y : ℂ} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖x^3 - y^3‖ ≤ 3*B^2*‖x-y‖ := by
  rw [show x^3-y^3 = (x^2+x*y+y^2)*(x-y) by ring, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_pow,norm_mul,norm_pow]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2,mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)]

def residualSize (R D E : ℝ) (c : ℂ) :=
  D^2 + E + ‖c‖ * (3*(16*R+1)^2*D)

def localError (ν : Measure ℂ) (G u : ℂ → ℂ) (c x : ℂ) :=
  -(u x)^2/2 + (G (x + u x) - c*x^3) + 2*(J ν u x - average ν u x)

theorem error_bound (hr : 1 ≤ R) (supp : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (hu : Holo R u) (small : D ≤ 1/8) (ub : ∀ z, ‖z‖ ≤ 16*R → ‖u z‖ ≤ D)
    (cubic : ∀ w, ‖w‖ ≤ 16*R+1 → ‖G w - c*w^3‖ ≤ E)
    {x : ℂ} (hx : ‖x‖ ≤ 16*R) :
    ‖localError ν G u c x‖ ≤ residualSize R D E c := by
  have b := ub x hx
  have bx : ‖x+u x‖ ≤ 16*R+1 := (norm_add_le _ _).trans (by linarith)
  have gc : ‖G (x+u x) - c*x^3‖ ≤ E + ‖c‖ * (3*(16*R+1)^2*D) := by
    have a := cube_lip bx (show ‖x‖ ≤ 16*R+1 by linarith)
    rw [add_sub_cancel_left] at a
    refine (norm_sub_le_norm_sub_add_norm_sub _ (c*(x+u x)^3) _).trans ?_
    rw [← mul_sub,norm_mul]
    exact add_le_add (cubic _ bx) (mul_le_mul_of_nonneg_left
      (a.trans (mul_le_mul_of_nonneg_left b (by positivity))) (norm_nonneg _))
  have j := J_remainder hr supp hu small ub hx
  unfold localError residualSize
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  simp only [norm_mul,norm_div,norm_neg,norm_pow,Complex.norm_ofNat]
  linarith only [j,gc,pow_le_pow_left₀ (norm_nonneg _) b 2,sq_nonneg D]

/-- No assumption on the residual of u−ℒu−cx² is needed. -/
theorem quadratic_bound (hr : 1 ≤ R) (supp : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (hu : Holo R u) (small : D ≤ 1/8) (ub : ∀ z, ‖z‖ ≤ 16*R → ‖u z‖ ≤ D)
    (cubic : ∀ w, ‖w‖ ≤ 16*R+1 → ‖G w - c*w^3‖ ≤ E)
    (fix : ∀ z, ‖z‖ ≤ 16*R →
      u z = dd (fun y => -(u y)^2/2 + G (y+u y) + 2*J ν u y) z 0)
    {x : ℂ} (hx : ‖x‖ ≤ 16*R) :
    29 * ‖u x - quadratic c x‖ ≤ 30 * (residualSize R D E c / (8*R)) := by
  refine inverse_disk ν c hr supp hu ?_ hx
  intro z hz
  have h := recover (fun y => -(u y)^2/2 + G (y+u y) + 2*J ν u y) z 0
  rw [sub_zero,← fix z hz.le] at h
  have k := recover (average ν u) z 0
  rw [sub_zero] at k
  have key : z * (u z - picard ν u z - c*z^2) =
      localError ν G u c z - localError ν G u c 0 := by
    unfold localError picard
    rw [mul_sub,mul_sub,mul_left_comm z (2:ℂ),h,k]
    ring
  have b := norm_sub_le (localError ν G u c z) (localError ν G u c 0)
  rw [← key,norm_mul,hz] at b
  rw [le_div_iff₀ (by linarith : (0:ℝ)<8*R)]
  linarith only [b,error_bound hr supp hu small ub cubic hz.le,
    error_bound hr supp hu small ub cubic (x:=0) (by rw [norm_zero];linarith)]

/-- The log divided difference, including the diagonal. The leading
    term c(x+y) has zero mixed second variation against zero-mass
    perturbations. The bound is quadratic on the whole smaller bidisk. -/
theorem log_curvature (hr : 1 ≤ R) (supp : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (hu : Holo R u) (small : D ≤ 1/8) (ub : ∀ z, ‖z‖ ≤ 16*R → ‖u z‖ ≤ D)
    (cubic : ∀ w, ‖w‖ ≤ 16*R+1 → ‖G w - c*w^3‖ ≤ E)
    (fix : ∀ z, ‖z‖ ≤ 16*R →
      u z = dd (fun y => -(u y)^2/2 + G (y+u y) + 2*J ν u y) z 0)
    {x y : ℂ} (hx : ‖x‖ ≤ 4*R) (hy : ‖y‖ ≤ 4*R) :
    ‖Complex.log (1+dd u x y) - c*(x+y)‖ ≤
      (D/6)^2 + 30*(residualSize R D E c / (8*R))/29/6 := by
  have hd : 0 ≤ D := (norm_nonneg _).trans (ub x (by linarith))
  have big : 4*R < 16*R := by linarith
  have hp : 0 ≤ 4*R := by linarith
  have div (z : ℝ) (hz : 0 ≤ z) : 2*z / (16*R-4*R) ≤ z/6 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ)<16*R-4*R)]
    linarith only [mul_le_mul_of_nonneg_left hr hz]
  have b := (dd_disk big hp hu ub hy (hx.trans big.le)).trans (div _ hd)
  have logerr : ‖Complex.log (1+dd u x y) - dd u x y‖ ≤ (D/6)^2 := by
    have k : (1 - ‖dd u x y‖)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0 < 1 - ‖dd u x y‖)]
      linarith
    refine (Complex.norm_log_one_add_sub_self_le (show ‖dd u x y‖ < 1 by linarith)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left k (sq_nonneg ‖dd u x y‖),
      pow_le_pow_left₀ (norm_nonneg _) b 2]
  let K := 30 * (residualSize R D E c / (8*R))/29
  have kb (z : ℂ) (hz : ‖z‖ ≤ 16*R) : ‖(u-quadratic c) z‖ ≤ K := by
    unfold K
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 29), mul_comm]
    exact quadratic_bound hr supp hu small ub cubic fix hz
  have q := (dd_disk big hp (DiffContOnCl.sub hu (quad_holo c).diffContOnCl) kb hy
      (hx.trans big.le)).trans (div K ((norm_nonneg _).trans (kb x (hx.trans big.le))))
  have yint : y ∈ ball (0:ℂ) (16*R) := by rw [mem_ball,dist_zero_right]; linarith
  rw [dd_sub (DiffContOnCl.differentiableAt hu isOpen_ball yint)
    (quad_holo c y),dd_quadratic] at q
  exact (norm_sub_le_norm_sub_add_norm_sub _ (dd u x y) _).trans (add_le_add logerr q)

/-- The same fixed point cancels first variations in every block.
    The remaining slope on the top block vanishes on the trace slice.
    At each later block the bound on the unshifted gradient supplies
    the curvature estimate with no further residual hypothesis. -/
theorem solve_affine {ι : Type} [Fintype ι] {laws : ι → Measure ℂ}
    [∀ l, IsProbabilityMeasure (laws l)]
    {K : Gradient ι R} {a q : ι → ℝ}
    (d : Data laws K a q) (top : ι) {A : ℝ}
    (pos : 0 ≤ A) (small : A ≤ 1/16) (sizes : ∀ l, a l ≤ A) :
    ∃ v ∈ analyticSet ι R, ‖v‖ ≤ 2*A ∧
      (∀ l, 3 * ‖v l‖ ≤ 4 * (a l + 2*A*q l)) ∧
      (∫ z, ext (v top) z ∂laws top) = 0 ∧
      (∀ l, ∃ b m : ℂ, (l ≠ top → m = 0) ∧ ∀ x : ℂ, ‖x‖ ≤ 16*R →
          -(x+ext (v l) x)^2/2 + K v l (x+ext (v l) x) + x^2/2 +
             2*J (laws l) (ext (v l)) x = b + m*x) ∧
      (∀ l, l ≠ top → ∀ (c : ℂ) (E : ℝ),
         (∀ w : ℂ, ‖w‖ ≤ 16*R+1 → ‖K v l w - c*w^3‖ ≤ E) →
          ∀ x y : ℂ, ‖x‖ ≤ 4*R → ‖y‖ ≤ 4*R →
            ‖Complex.log (1+dd (ext (v l)) x y) - c*(x+y)‖ ≤
              (‖v l‖/6)^2 + 30*(residualSize R ‖v l‖ E c / (8*R))/29/6) := by
  obtain ⟨v,hv,bv,refined,trace,eq,_⟩ := solve d top pos small sizes
  refine ⟨v,hv,bv,refined,trace,?_,?_⟩
  · intro l
    refine ⟨-(ext (v l) 0)^2/2 + K v l (ext (v l) 0) + 2*J (laws l) (ext (v l)) 0,
      beta (laws l) (l=top) (raw laws K v l),fun hl => by simp [beta,hl],?_⟩
    intro x hx
    exact first_variation (ext (v l)) (K v l) (J (laws l) (ext (v l))) _ (eq l x hx)
  · intro l hl c E cubic x y hx hy
    have hs : ‖v l‖ ≤ 1/8 := (norm_le_pi_norm v l).trans (by linarith)
    apply log_curvature d.radius (d.supp l) (hv l) hs
      (fun z _ => ext_norm (v l) z) cubic _ hx hy
    intro z hz
    simpa only [beta,if_neg hl,sub_zero] using eq l z hz

#print axioms cube_lip
#print axioms error_bound
#print axioms quadratic_bound
#print axioms log_curvature
#print axioms solve_affine
end OPAC038.Coupled
