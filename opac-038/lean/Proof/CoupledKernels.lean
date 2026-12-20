import CoupledRefinement

/-!
# From holomorphic first and second kernels to the coupled bounds

The secant of the reciprocal of a trace is exact. The two endpoint
denominators replace a path integral of the Hessian. K below incorporates
the ratio of block sizes arising from the normalized measure derivatives.
-/
noncomputable section
open Filter Topology MeasureTheory Metric
open scoped Classical
open OPAC038.TransportFix
namespace OPAC038.Coupled

theorem reciprocal_secant {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) :
    z/a - z/b = -(z/(a*b))*(a-b) := by
  field_simp
  ring

variable {R : ℝ} {ι : Type} [Fintype ι]

theorem kernel_disk {D : ℝ} (hr : 1 ≤ R) {k : ℂ → ℂ}
    (hk : DiffContOnCl ℂ k (ball 0 (40*R)))
    (hb : ∀ z, ‖z‖ ≤ 40*R → ‖k z‖ ≤ D)
    {x y : ℂ} (hx : ‖x‖ ≤ 16*R+1) (hy : ‖y‖ ≤ 16*R+1) :
    ‖k x-k y‖ ≤ D/8*‖x-y‖ := by
  have hD := (norm_nonneg _).trans (hb x (by linarith))
  have h := dd_disk (show 16*R+1 < 40*R by linarith) (by linarith) hk hb hy (by linarith : ‖x‖ ≤ 40*R)
  have b : ‖dd k x y‖ ≤ D/8 := by
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 40*R-(16*R+1))]
    linarith only [mul_le_mul_of_nonneg_left hr hD,hD]
  rw [← recover k x y,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right b (norm_nonneg _)

structure KernelData (laws : ι → Measure ℂ) (G : Gradient ι R)
    (a q : ι → ℝ) (k : ι → ι → ℝ) : Prop where
  radius : 1 ≤ R
  supp : ∀ l, ∀ᵐ y ∂laws l, ‖y‖ ≤ R
  gap : ∀ l, 0 ≤ q l ∧ q l ≤ 1/4
  base : ∀ l z, ‖z‖ ≤ 16*R → ‖G 0 l z‖ ≤ 4*a l
  positive : ∀ l j, 0 ≤ k l j
  diagonal : ∀ l, k l l ≤ 1
  others : ∀ l, ∑ j ∈ Finset.univ.erase l, k l j ≤ 8 * q l
  analytic : ∀ u ∈ analyticSet ι R, ‖u‖ ≤ 1/8 →
    ∀ l, DiffContOnCl ℂ (G u l) (ball 0 (40*R))
  first : ∀ u ∈ analyticSet ι R, ‖u‖ ≤ 1/8 →
    ∀ l z, ‖z‖ ≤ 40*R → ‖G u l z‖ ≤ 1
  secant : ∀ u ∈ analyticSet ι R, ‖u‖ ≤ 1/8 →
    ∀ v ∈ analyticSet ι R, ‖v‖ ≤ 1/8 → ∀ l z, ‖z‖ ≤ 16*R+1 →
      ∃ K : ι → ℂ → ℂ, (∀ j, DiffContOnCl ℂ (K j) (ball 0 (40*R))) ∧
        (∀ j w, ‖w‖ ≤ 40*R → ‖K j w‖ ≤ k l j) ∧
        G u l z - G v l z =
          ∑ j, ∫ y, (K j (y + ext (u j) y) - K j (y + ext (v j) y)) ∂laws j

variable {laws : ι → Measure ℂ} [∀ l, IsProbabilityMeasure (laws l)]
  {G : Gradient ι R} {a q : ι → ℝ} {k : ι → ι → ℝ}

/-- The residual off-diagonal errors are aggregated only after
    exploiting the scale of each displacement. -/
theorem KernelData.image_lip (s : KernelData laws G a q k)
    {u v : ι → Disk R} (hu : u ∈ analyticSet ι R) (bu : ‖u‖ ≤ 1/8)
    (hv : v ∈ analyticSet ι R) (bv : ‖v‖ ≤ 1/8)
    (l : ι) {z : ℂ} (hz : ‖z‖ ≤ 16*R+1) :
    ‖G u l z - G v l z‖ ≤ k l l/8 * ‖u l-v l‖ + q l * ‖u-v‖ := by
  obtain ⟨K,hK,bK,eq⟩ := s.secant u hu bu v hv bv l z hz
  rw [eq]
  have bound (j : ι) :
      ‖∫ y, (K j (y + ext (u j) y) - K j (y + ext (v j) y)) ∂laws j‖ ≤ k l j/8 * ‖u j-v j‖ := by
    refine (norm_integral_le_of_norm_le_const (C:=k l j/8 * ‖u j-v j‖)
      (μ:=laws j) (f:=fun y => K j (y + ext (u j) y) - K j (y + ext (v j) y)) ?_).trans ?_
    · filter_upwards [s.supp j] with y hy
      have hx : ‖y + ext (u j) y‖ ≤ 16*R+1 :=
        (norm_add_le _ _).trans (by linarith [s.radius,size bu j y])
      have hw : ‖y + ext (v j) y‖ ≤ 16*R+1 :=
        (norm_add_le _ _).trans (by linarith [s.radius,size bv j y])
      have d := kernel_disk s.radius (hK j) (bK j) hx hw
      rw [add_sub_add_left_eq_sub] at d
      exact d.trans (mul_le_mul_of_nonneg_left (ext_sub_norm _ _ _)
        (div_nonneg (s.positive l j) (by norm_num)))
    · simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => bound j)).trans ?_)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase l, k l j / 8 * ‖u-v‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u-v) j)
        (div_nonneg (s.positive l j) (by norm_num))
    _ ≤ q l * ‖u-v‖ := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
      exact mul_le_mul_of_nonneg_right (by linarith [s.others l]) (norm_nonneg _)

theorem KernelData.toData (s : KernelData laws G a q k) : Data laws G a q where
  radius := s.radius
  supp := s.supp
  gap := s.gap
  base := s.base
  analytic := by
    intro u hu bu l
    exact (s.analytic u hu bu l).mono (ball_subset_ball (by linarith [s.radius]))
  kernel := by
    intro u hu bu v hv bv l z w hz hw
    refine (norm_sub_le_norm_sub_add_norm_sub _ (G u l w) _).trans ?_
    have b := kernel_disk s.radius (s.analytic u hu bu l) (s.first u hu bu l) hz hw
    have t := s.image_lip hu bu hv bv l hw
    linarith only [t,b,mul_le_mul_of_nonneg_right (s.diagonal l) (norm_nonneg (u l - v l))]

theorem KernelData.cubic (s : KernelData laws G a q k)
    {u : ι → Disk R} (hu : u ∈ analyticSet ι R) (bu : ‖u‖ ≤ 1/8)
    (l : ι) {c : ℂ} {E : ℝ}
    (baseCubic : ∀ w : ℂ, ‖w‖ ≤ 16*R+1 → ‖G 0 l w - c*w^3‖ ≤ E)
    (z : ℂ) (hz : ‖z‖ ≤ 16*R+1) :
    ‖G u l z - c*z^3‖ ≤ k l l/8 * ‖u l‖ + q l * ‖u‖ + E := by
  have h := s.image_lip hu bu (zero_analytic ι R) (by simp) l hz
  rw [Pi.zero_apply,sub_zero,sub_zero] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (G 0 l z) _).trans (add_le_add h (baseCubic z hz))


/-- One common exact displacement, a trace-only slope in the first
    variation, and the small mixed remainder on later blocks.
    The cubic comparison is required only at the unperturbed laws. -/
theorem KernelData.transport (s : KernelData laws G a q k)
    (top : ι) {A : ℝ} (pos : 0 ≤ A) (small : A ≤ 1/16) (sizes : ∀ l, a l ≤ A)
    (c : ι → ℂ) (E : ι → ℝ)
    (baseCubic : ∀ l, l ≠ top → ∀ z : ℂ, ‖z‖ ≤ 16*R+1 →
      ‖G 0 l z - c l*z^3‖ ≤ E l) :
    ∃ v ∈ analyticSet ι R, ‖v‖ ≤ 2*A ∧
      (∀ l, 3 * ‖v l‖ ≤ 4 * (a l + 2*A*q l)) ∧
      (∫ z, ext (v top) z ∂laws top) = 0 ∧
      (∀ l, ∃ b m : ℂ, (l ≠ top → m = 0) ∧ ∀ x : ℂ, ‖x‖ ≤ 16*R →
          -(x+ext (v l) x)^2/2 + G v l (x+ext (v l) x) + x^2/2 +
             2*J (laws l) (ext (v l)) x = b + m*x) ∧
      (∀ l, l ≠ top → ∀ x y : ℂ, ‖x‖ ≤ 4*R → ‖y‖ ≤ 4*R →
            ‖Complex.log (1+dd (ext (v l)) x y) - c l*(x+y)‖ ≤
              (‖v l‖/6)^2 + 30*(residualSize R ‖v l‖
                (k l l/8 * ‖v l‖ + q l * ‖v‖ + E l) (c l) / (8*R))/29/6) := by
  obtain ⟨v,hv,bv,r,t,af,cu⟩ := solve_affine s.toData top pos small sizes
  refine ⟨v,hv,bv,r,t,af,?_⟩
  intro l hl
  exact cu l hl (c l) _ (s.cubic hv (by linarith) l (baseCubic l hl))

#print axioms KernelData.transport
#print axioms reciprocal_secant
#print axioms kernel_disk
#print axioms KernelData.image_lip
#print axioms KernelData.toData
#print axioms KernelData.cubic
end OPAC038.Coupled
