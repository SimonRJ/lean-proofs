import CoupledKernels

/-!
# Exact gradient secants for finite block logarithms

ι indexes ordered blocks, κ indexes the *active* powers. The numerator
is divided by the square of the size of the varied block. The size ratio
in the cross term belongs to the first kernel. It must not be applied
a second time to the secant.
-/
noncomputable section
open Filter MeasureTheory Metric
open scoped Classical
namespace OPAC038.Coupled

structure FiniteSource (ι κ : Type) where
  top : ι
  size : ι → ℕ
  height : ι → ℕ
  depth : ι → ℝ
  width : ι → ℝ
  frequency : κ → ℕ
  multiplicity : κ → ℕ

namespace FiniteSource

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ]
variable (s : FiniteSource ι κ) (laws : ι → Measure ℂ)

def weight (k : κ) (l : ι) : ℂ :=
  (s.size l : ℂ) * Complex.exp (-(s.frequency k : ℂ) * (s.depth l : ℂ))

/-- Displacement of one block in a power sum divided by its aligned value. -/
def A (k : κ) (l : ι) (z : ℂ) : ℂ :=
  s.weight k l / (∑ j, s.weight k j) *
    (Complex.exp (Complex.I * (s.frequency k : ℂ) * (s.width l : ℂ) * z) - 1)

def crossLog (g l : ι) (x y : ℂ) : ℂ :=
  let h := (s.depth g : ℂ) - (s.depth l : ℂ)
  Complex.log ((1 - Complex.exp (h + Complex.I *
    ((s.width l : ℂ) * y - (s.width g : ℂ) * x))) / (1 - Complex.exp h))

def oriented (l j : ι) (z y : ℂ) :=
  if l < j then s.crossLog l j z y else s.crossLog j l y z

def sineLog (l : ι) (x y : ℂ) : ℂ :=
  let t := (s.width l : ℂ) * (x-y) / 2
  if t = 0 then 0 else Complex.log (Complex.sin t / t)

/-- First derivative in direction δ_z−δ_0 of the pair terms. The final
    subtraction removes the top mean term only on the top diagonal. -/
def pairKernel (l j : ι) (z y : ℂ) : ℂ :=
  if l = j then
    2 * (s.sineLog l z y - s.sineLog l 0 y) - (if l = s.top then z*y else 0)
  else
    (s.size j : ℂ) / (s.size l : ℂ) * (s.oriented l j z y - s.oriented l j 0 y)

variable {R : ℝ}
def node (u : ι → Disk R) (j : ι) (y : ℂ) := y + ext (u j) y

def P (u : ι → Disk R) (k : κ) : ℂ :=
  1 + ∑ j, ∫ y, s.A k j (node u j y) ∂laws j

def num (k : κ) (l : ι) (z : ℂ) : ℂ :=
  (s.multiplicity k : ℂ) * s.A k l z / (s.size l : ℂ)^2

/-- The normalised gradient with the one-body quadratic and the top
    collective derivative removed. No approximation is made. -/
def gradient (u : ι → Disk R) (l : ι) (z : ℂ) : ℂ :=
  z^2/2 - Complex.I * s.height l * (s.width l : ℂ) * z / s.size l +
    (∑ k, s.num k l z / s.P laws u k) +
    ∑ j, ∫ y, s.pairKernel l j z (node u j y) ∂laws j

def coeff (u v : ι → Disk R) (k : κ) (l : ι) (z : ℂ) : ℂ :=
  -(s.num k l z / (s.P laws u k * s.P laws v k))

/-- The exact secant equals the normalised Hessian at equal endpoints,
    with the N_j/N_l change of normalisation already included. -/
def secant (u v : ι → Disk R) (l : ι) (z : ℂ) (j : ι) (y : ℂ) : ℂ :=
  (∑ k, s.coeff laws u v k l z * s.A k j y) +
    (s.pairKernel l j z y - s.pairKernel l j z 0)

/-- All real analytic inputs to the algebraic identity. -/
structure Regular (u : ι → Disk R) (l : ι) (z : ℂ) : Prop where
  nz : ∀ k, s.P laws u k ≠ 0
  intA : ∀ k j, Integrable (fun y => s.A k j (node u j y)) (laws j)
  intPair : ∀ j, Integrable (fun y => s.pairKernel l j z (node u j y)) (laws j)

omit [Fintype κ] in
theorem power_diff {u v : ι → Disk R} {l : ι} {z : ℂ}
    (hu : s.Regular laws u l z) (hv : s.Regular laws v l z) (k : κ) :
    s.num k l z / s.P laws u k - s.num k l z / s.P laws v k =
      ∑ j, ∫ y, s.coeff laws u v k l z *
        (s.A k j (node u j y) - s.A k j (node v j y)) ∂laws j := by
  rw [reciprocal_secant (hu.nz k) (hv.nz k)]
  change s.coeff laws u v k l z * (s.P laws u k - s.P laws v k) = _
  rw [P,P,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,integral_sub (hu.intA k j) (hv.intA k j)]

theorem secant_integral {u v : ι → Disk R} {l : ι} {z : ℂ}
    (hu : s.Regular laws u l z) (hv : s.Regular laws v l z) (j : ι) :
    (∫ y, (s.secant laws u v l z j (node u j y) -
        s.secant laws u v l z j (node v j y)) ∂laws j) =
    (∑ k, ∫ y, s.coeff laws u v k l z *
      (s.A k j (node u j y) - s.A k j (node v j y)) ∂laws j) +
    ((∫ y, s.pairKernel l j z (node u j y) ∂laws j) -
     (∫ y, s.pairKernel l j z (node v j y) ∂laws j)) := by
  let p := fun k y => s.coeff laws u v k l z *
    (s.A k j (node u j y) - s.A k j (node v j y))
  have hp (k : κ) (_ : k ∈ Finset.univ) : Integrable (p k) (laws j) :=
    ((hu.intA k j).sub (hv.intA k j)).const_mul _
  have hi : Integrable (fun y => ∑ k, p k y) (laws j) :=
    integrable_finset_sum _ hp
  have hj : Integrable (fun y => s.pairKernel l j z (node u j y) -
    s.pairKernel l j z (node v j y)) (laws j) := (hu.intPair j).sub (hv.intPair j)
  rw [← integral_sub (hu.intPair j) (hv.intPair j),
    ← integral_finset_sum Finset.univ hp,← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with y
  unfold secant
  rw [add_sub_add_comm,sub_sub_sub_cancel_right,← Finset.sum_sub_distrib]
  simp only [p,mul_sub]

theorem exact_secant {u v : ι → Disk R} {l : ι} {z : ℂ}
    (hu : s.Regular laws u l z) (hv : s.Regular laws v l z) :
    s.gradient laws u l z - s.gradient laws v l z =
      ∑ j, ∫ y, (s.secant laws u v l z j (node u j y) -
        s.secant laws u v l z j (node v j y)) ∂laws j := by
  unfold gradient
  rw [add_sub_add_comm,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  simp_rw [s.power_diff laws hu hv,s.secant_integral laws hu hv]
  rw [Finset.sum_comm, Finset.sum_add_distrib]


omit [LinearOrder ι] [Fintype κ] in
theorem continuous_A (k : κ) (l : ι) : Continuous (s.A k l) := by
  unfold A
  exact continuous_const.mul ((continuous_const.mul continuous_id).cexp.sub continuous_const)

omit [LinearOrder ι] [Fintype κ] in
/-- The logarithmic term of the concrete gradient is the complex
    derivative of the power log in the point-mass direction. -/
theorem power_variation (u : ι → Disk R) (k : κ) (l : ι) (z : ℂ)
    (h : s.P laws u k ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℂ => ((s.multiplicity k : ℂ)/(s.size l : ℂ)^2) *
      Complex.log (s.P laws u k + t * (s.A k l z - s.A k l 0)))
      (s.num k l z / s.P laws u k) 0 := by
  have a := ((hasDerivAt_id' (0:ℂ)).mul_const (s.A k l z - s.A k l 0)).const_add (s.P laws u k)
  have ht := (a.clog (by simpa using h)).const_mul ((s.multiplicity k : ℂ)/(s.size l : ℂ)^2)
  have e : s.A k l 0 = 0 := by simp [A]
  convert ht using 1
  simp only [e,zero_mul,sub_zero,one_mul,add_zero,num]
  ring

variable [∀ i, IsProbabilityMeasure (laws i)]

omit [LinearOrder ι] in
theorem int_shift {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hr : 1 ≤ R) (supp : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (u : ι → Disk R) (bu : ‖u‖ ≤ 1/8) (j : ι) {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall 0 (40*R))) :
    Integrable (fun y => f (node u j y)) μ := by
  have hs : ∀ᵐ y ∂μ, y ∈ closedBall (0 : ℂ) R := by simpa [mem_closedBall] using supp
  rw [← Measure.restrict_eq_self_of_ae_mem hs]
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hn : ContinuousOn (node u j) (closedBall (0:ℂ) R) :=
    continuousOn_id.add ((ext_cont (u j)).mono (closedBall_subset_closedBall (by linarith)))
  apply hf.comp hn
  intro y hy
  rw [mem_closedBall,dist_zero_right] at hy ⊢
  exact (norm_add_le _ _).trans (by linarith [OPAC038.Coupled.size bu j y])


/-- The scalar test only depends on sizes, depths, widths and frequencies. -/
def traceCost (R : ℝ) (p : κ) (j : ι) : ℝ :=
  ‖s.weight p j / (∑ i, s.weight p i)‖ *
    (3 * (Real.exp (‖Complex.I * (s.frequency p : ℂ) * (s.width j : ℂ)‖ *
      (R+1)) - 1))

omit [LinearOrder ι] [Fintype κ] in
theorem trace_bound (supp : ∀ j, ∀ᵐ y ∂laws j, ‖y‖ ≤ R)
    (u : ι → Disk R) (bu : ‖u‖ ≤ 1/8) (p : κ) :
    ‖s.P laws u p - 1‖ ≤ ∑ j, s.traceCost R p j := by
  unfold P
  rw [add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  have h : ∀ᵐ y ∂laws j, ‖s.A p j (node u j y)‖ ≤ s.traceCost R p j := by
    filter_upwards [supp j] with y hy
    have hy' : ‖node u j y‖ ≤ R+1 :=
      (norm_add_le _ _).trans (by linarith [OPAC038.Coupled.size bu j y])
    unfold A traceCost
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (OPAC038.Torus.Dominance.exp_difference _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hy' (norm_nonneg _))) le_rfl) (by norm_num)
  simpa using norm_integral_le_of_norm_le_const (μ:=laws j)
    (f:=fun y => s.A p j (node u j y)) h

/-- These are bounds at the reference and on explicit kernels.
    No Lipschitz condition on the composed map is assumed. -/
structure Bounds (R : ℝ) (a q : ι → ℝ) (k : ι → ι → ℝ) : Prop where
  radius : 1 ≤ R
  supp : ∀ j, ∀ᵐ y ∂laws j, ‖y‖ ≤ R
  gap : ∀ l, 0 ≤ q l ∧ q l ≤ 1/4
  small : ∀ l, a l ≤ 1/16
  pos : ∀ l j, 0 ≤ k l j
  rows : ∀ l, ∑ j, k l j ≤ 1/4
  offdiag : ∀ l, ∑ j ∈ @Finset.erase ι (fun a b => Classical.propDecidable (a=b)) Finset.univ l, k l j ≤ 8 * q l
  base : ∀ l z, ‖z‖ ≤ 40*R → ‖s.gradient laws (0 : ι → Disk R) l z‖ ≤ 4*a l
  trace : ∀ p, ∑ j, s.traceCost R p j ≤ 1/2
  analytic : ∀ u ∈ analyticSet ι R, ‖u‖ ≤ 1/8 → ∀ l,
    DiffContOnCl ℂ (s.gradient laws u l) (ball 0 (40*R))
  kernels : ∀ u ∈ analyticSet ι R, ‖u‖ ≤ 1/8 →
    ∀ v ∈ analyticSet ι R, ‖v‖ ≤ 1/8 → ∀ l z, ‖z‖ ≤ 40*R → ∀ j,
      DiffContOnCl ℂ (s.secant laws u v l z j) (ball 0 (40*R)) ∧
      ∀ w, ‖w‖ ≤ 40*R → ‖s.secant laws u v l z j w‖ ≤ k l j

variable {s laws} {a q : ι → ℝ} {k : ι → ι → ℝ}

theorem Bounds.regular (b : s.Bounds laws R a q k) {u : ι → Disk R}
    (hu : u ∈ analyticSet ι R) (bu : ‖u‖ ≤ 1/8) (l : ι) {z : ℂ} (hz : ‖z‖ ≤ 40*R) :
    s.Regular laws u l z where
  nz p := by
    intro h
    have t := (s.trace_bound laws b.supp u bu p).trans (b.trace p)
    rw [h,zero_sub,norm_neg,norm_one] at t
    norm_num at t
  intA p j := int_shift b.radius (b.supp j) u bu j (s.continuous_A p j).continuousOn
  intPair j := by
    apply int_shift b.radius (b.supp j) u bu j (f:=s.pairKernel l j z)
    have h := (b.kernels u hu bu u hu bu l z hz j).1.continuousOn_ball
    have c : Continuous (fun y => ∑ p, s.coeff laws u u p l z * s.A p j y) :=
      continuous_finset_sum _ (fun p _ => continuous_const.mul (s.continuous_A p j))
    apply ((h.sub c.continuousOn).add (continuousOn_const (c:=s.pairKernel l j z 0))).congr
    intro y _
    unfold secant
    ring

theorem Bounds.full (b : s.Bounds laws R a q k) {u : ι → Disk R}
    (hu : u ∈ analyticSet ι R) (bu : ‖u‖ ≤ 1/8) (l : ι) {z : ℂ} (hz : ‖z‖ ≤ 40*R) :
    ‖s.gradient laws u l z‖ ≤ 1 := by
  have oz := zero_analytic ι R
  have bz : ‖(0 : ι → Disk R)‖ ≤ 1/8 := by simp
  have diff := s.exact_secant laws (b.regular hu bu l hz) (b.regular oz bz l hz)
  have cost (j : ι) :
      ‖∫ y, (s.secant laws u 0 l z j (node u j y) -
        s.secant laws u 0 l z j (node (0 : ι → Disk R) j y)) ∂laws j‖ ≤ 2*k l j := by
    have p := (b.kernels u hu bu 0 oz bz l z hz j).2
    refine (norm_integral_le_of_norm_le_const (C:=2*k l j) (μ:=laws j)
      (f:= fun y => s.secant laws u 0 l z j (node u j y) -
        s.secant laws u 0 l z j (node (0 : ι → Disk R) j y)) ?_).trans ?_
    · filter_upwards [b.supp j] with y hy
      have p1 := p (node u j y) ((norm_add_le _ _).trans (by linarith [OPAC038.Coupled.size bu j y,b.radius]))
      have p2 := p (node (0 : ι → Disk R) j y)
        ((norm_add_le _ _).trans (by linarith [OPAC038.Coupled.size bz j y,b.radius]))
      exact (norm_sub_le _ _).trans ((add_le_add p1 p2).trans_eq (by ring))
    · simp
  have bd : ‖s.gradient laws u l z - s.gradient laws (0 : ι → Disk R) l z‖ ≤ 1/2 := by
    rw [diff]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => cost j)).trans ?_)
    rw [← Finset.mul_sum]
    linarith only [b.rows l]
  linarith only [norm_sub_norm_le (s.gradient laws u l z)
    (s.gradient laws (0 : ι → Disk R) l z),bd,b.base l z hz,b.small l]

theorem Bounds.toKernels (b : s.Bounds laws R a q k) :
    KernelData laws (s.gradient laws : Gradient ι R) a q k where
  radius := b.radius
  supp := b.supp
  gap := b.gap
  base l z hz := b.base l z (by linarith [b.radius])
  positive := b.pos
  diagonal l := by
    have t := Finset.single_le_sum (f:=k l) (fun j _ => b.pos l j) (Finset.mem_univ l)
    exact t.trans ((b.rows l).trans (by norm_num))
  others := b.offdiag
  analytic := b.analytic
  first := fun _ hu bu l _ hz => b.full hu bu l hz
  secant := by
    intro u hu bu v hv bv l z hz
    have big : ‖z‖ ≤ 40*R := by linarith [b.radius]
    have c := b.kernels u hu bu v hv bv l z big
    exact ⟨s.secant laws u v l z,fun j => (c j).1,fun j => (c j).2,
      s.exact_secant laws (b.regular hu bu l big) (b.regular hv bv l big)⟩

#print axioms trace_bound
#print axioms Bounds.full
#print axioms Bounds.toKernels

#print axioms power_diff
#print axioms secant_integral
#print axioms exact_secant
#print axioms power_variation
#print axioms Bounds.regular
end FiniteSource
end OPAC038.Coupled
