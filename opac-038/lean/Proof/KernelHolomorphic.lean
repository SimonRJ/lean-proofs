import TransportBranches
import CoupledTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Holomorphic finite kernels, including their diagonal and integrals

Geometric separation gives holomorphy on a disk larger than the one
used for the derivative bounds. For the integral we need only compact
boundedness. This is separate from the uniform quantitative estimates.
-/
noncomputable section
open Filter Topology MeasureTheory Metric
open scoped Classical
namespace OPAC038.Coupled.FiniteSource

variable {ι κ : Type} [LinearOrder ι] {s : FiniteSource ι κ} {R : ℝ}

structure Domain (s : FiniteSource ι κ) (R : ℝ) : Prop where
  hr : 1 ≤ R
  first : ∀ i, s.top ≤ i
  ht : 0 < s.width s.top
  ord : ∀ i, s.width s.top ≤ s.width i
  small : s.width s.top * (16*(4*R)+1) ≤ 1/100
  later : ∀ i, i ≠ s.top → s.width i * (16*(4*R)+1) ≤ s.depth i/8
  cap : ∀ i, i ≠ s.top → s.depth i ≤ 1/1000
  sep : ∀ i j, i < j → s.depth i ≤ s.depth j/2

theorem Domain.part (d : s.Domain R) (i : ι) {z : ℂ} (hz : ‖z‖ ≤ 40*R) :
    ‖(s.width i : ℂ)*z‖ ≤ s.width i*(16*(4*R)+1) := by
  have p := d.ht.trans_le (d.ord i)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  exact mul_le_mul_of_nonneg_left (by linarith [d.hr]) p.le

theorem Domain.cross_pos (d : s.Domain R) {i j : ι} (lt : i < j)
    {x y : ℂ} (hx : ‖x‖ ≤ 40*R) (hy : ‖y‖ ≤ 40*R) :
    let h := (s.depth i : ℂ) - (s.depth j : ℂ)
    ((1 - Complex.exp (h + Complex.I *
        ((s.width j : ℂ) * y - (s.width i : ℂ) * x))) /
        (1 - Complex.exp h)) ∈ Complex.slitPlane := by
  have radius : 0 < 16*(4*R)+1 := by linarith [d.hr]
  have wj := d.later j (ne_of_gt ((d.first i).trans_lt lt))
  have dj : 0 < s.depth j := by
    linarith only [wj,mul_pos (d.ht.trans_le (d.ord j)) radius]
  have wi : s.width i * (16*(4*R)+1) ≤ s.depth j/8 := by
    by_cases q : i = s.top
    · subst i
      exact (mul_le_mul_of_nonneg_right (d.ord j) radius.le).trans wj
    · linarith only [d.later i q,d.sep i j lt,dj]
  apply Or.inl
  apply cross_ratio_re (d.sep i j lt) dj
  rw [norm_mul,Complex.norm_I,one_mul]
  refine (norm_sub_le _ _).trans ?_
  linarith only [d.part i hx,d.part j hy,wi,wj]

theorem Domain.sine_small (d : s.Domain R) (i : ι)
    {x y : ℂ} (hx : ‖x‖ ≤ 40*R) (hy : ‖y‖ ≤ 40*R) :
    ‖(s.width i : ℂ)*(x-y)/2‖ ≤ 1/100 := by
  have w : s.width i * (16*(4*R)+1) ≤ 1/100 := by
    by_cases q : i = s.top
    · exact q.symm ▸ d.small
    · linarith only [d.later i q,d.cap i q]
  rw [norm_div,Complex.norm_ofNat,mul_sub]
  linarith only [d.part i hx,d.part i hy,w,
    norm_sub_le ((s.width i : ℂ)*x) ((s.width i : ℂ)*y)]

theorem log_sinc_at {t : ℂ} (bt : ‖t‖ ≤ 1/100) :
    DifferentiableAt ℂ (fun z => if z = 0 then 0 else Complex.log (Complex.sin z / z)) t := by
  have eq : (fun z : ℂ => if z = 0 then 0 else Complex.log (Complex.sin z / z)) =
      fun z => Complex.log (dslope Complex.sin 0 z) := by
    funext z
    by_cases h : z=0
    · simp [h,dslope_same,Complex.deriv_sin]
    · rw [if_neg h, dslope_of_ne _ h, slope_def_module,smul_eq_mul,Complex.sin_zero,
        sub_zero,sub_zero,div_eq_inv_mul]
  rw [eq]
  have h : DifferentiableAt ℂ (dslope Complex.sin 0) t :=
    ((Complex.differentiableOn_dslope (univ_mem : Set.univ ∈ 𝓝 (0:ℂ))).mpr
        Complex.differentiable_sin.differentiableOn).differentiableAt univ_mem
  apply h.clog
  by_cases ht : t=0
  · simp [ht,dslope_same,Complex.deriv_sin,Complex.slitPlane]
  · rw [dslope_of_ne _ ht,slope_def_module,smul_eq_mul,Complex.sin_zero,sub_zero,
      sub_zero, ← div_eq_inv_mul]
    have close := (sine_ratio_close bt ht).trans_lt (by linarith : ‖t‖ < 1)
    simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one close

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {X Y : E → ℂ} {w : E}

theorem Domain.cross_at (d : s.Domain R) {i j : ι} (lt : i < j)
    (dx : DifferentiableAt ℂ X w) (dy : DifferentiableAt ℂ Y w)
    (hx : ‖X w‖ ≤ 40*R) (hy : ‖Y w‖ ≤ 40*R) :
    DifferentiableAt ℂ (fun z => s.crossLog i j (X z) (Y z)) w := by
  unfold crossLog
  dsimp only
  apply DifferentiableAt.clog
  · fun_prop
  · exact d.cross_pos lt hx hy

theorem Domain.sine_at (d : s.Domain R) (i : ι)
    (dx : DifferentiableAt ℂ X w) (dy : DifferentiableAt ℂ Y w)
    (hx : ‖X w‖ ≤ 40*R) (hy : ‖Y w‖ ≤ 40*R) :
    DifferentiableAt ℂ (fun z => s.sineLog i (X z) (Y z)) w := by
  have ht : DifferentiableAt ℂ (fun z => (s.width i : ℂ)*(X z - Y z)/2) w := by fun_prop
  exact (log_sinc_at (d.sine_small i hx hy)).comp w ht

theorem Domain.oriented_at (d : s.Domain R) {i j : ι} (ne : i ≠ j)
    (dx : DifferentiableAt ℂ X w) (dy : DifferentiableAt ℂ Y w)
    (hx : ‖X w‖ ≤ 40*R) (hy : ‖Y w‖ ≤ 40*R) :
    DifferentiableAt ℂ (fun z => s.oriented i j (X z) (Y z)) w := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · simp only [oriented,if_pos lt]
    exact d.cross_at lt dx dy hx hy
  · simp only [oriented,if_neg (not_lt_of_ge gt.le)]
    exact d.cross_at gt dy dx hy hx

theorem Domain.pair_at (d : s.Domain R) (i j : ι)
    (dx : DifferentiableAt ℂ X w) (dy : DifferentiableAt ℂ Y w)
    (hx : ‖X w‖ ≤ 40*R) (hy : ‖Y w‖ ≤ 40*R) :
    DifferentiableAt ℂ (fun z => s.pairKernel i j (X z) (Y z)) w := by
  have h0 : ‖(0:ℂ)‖ ≤ 40*R := by rw [norm_zero]; linarith [d.hr]
  have dz : DifferentiableAt ℂ (fun _ : E => (0:ℂ)) w := differentiableAt_const _
  by_cases ne : i = j
  · simp only [pairKernel, if_pos ne]
    apply DifferentiableAt.sub
    · exact ((d.sine_at i dx dy hx hy).sub (d.sine_at i dz dy h0 hy)).const_mul _
    · by_cases ht : i = s.top
      · simp only [if_pos ht]
        exact dx.mul dy
      · simp only [if_neg ht]
        exact differentiableAt_const _
  · simp only [pairKernel,if_neg ne]
    exact ((d.oriented_at ne dx dy hx hy).sub (d.oriented_at ne dz dy h0 hy)).const_mul _

theorem holo_of_at {f : ℂ → ℂ} {r : ℝ} (h : ∀ x : ℂ, ‖x‖ ≤ r → DifferentiableAt ℂ f x) :
    DiffContOnCl ℂ f (ball 0 r) := by
  refine DiffContOnCl.mk_ball ?_ ?_
  · intro x hx
    exact (h x (by simpa [mem_closedBall] using ball_subset_closedBall hx)).differentiableWithinAt
  · intro x hx
    exact (h x (by simpa [mem_closedBall] using hx)).continuousAt.continuousWithinAt

variable [Fintype ι] [Fintype κ]

theorem Domain.secant (d : s.Domain R) (laws : ι → Measure ℂ) (u v : ι → Disk R)
    (i : ι) (z : ℂ) (hz : ‖z‖ ≤ 40*R) (j : ι) :
    DiffContOnCl ℂ (s.secant laws u v i z j) (ball 0 (40*R)) := by
  apply holo_of_at
  intro x hx
  unfold FiniteSource.secant
  apply DifferentiableAt.add
  · apply DifferentiableAt.sum
    intro p _
    unfold A
    fun_prop
  · exact (d.pair_at i j (differentiableAt_const _) (differentiableAt_id') hz hx).sub_const _

/-- Uniform boundedness on one fixed compact disk suffices for
differentiation of the integral. No asymptotic bound enters. -/
theorem holo_average {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {r : ℝ} {f : ℂ → ℂ → ℂ} {B : ℝ}
    (hol : ∀ᵐ y ∂μ, DiffContOnCl ℂ (f y) (ball 0 r))
    (fb : ∀ᵐ y ∂μ, ∀ x, ‖x‖ ≤ r → ‖f y x‖ ≤ B)
    (fi : ∀ x, ‖x‖ ≤ r → Integrable (fun y => f y x) μ) :
    DiffContOnCl ℂ (fun x => ∫ y, f y x ∂μ) (ball 0 r) := by
  refine DiffContOnCl.mk_ball ?_ ?_
  · intro x hx
    have h : ‖x‖ < r := by simpa [mem_ball] using hx
    have near : ∀ᶠ w in 𝓝[≠] x, ‖w‖ ≤ r :=
      (eventually_nhdsWithin_of_eventually_nhds
        (closedBall_mem_nhds_of_mem hx : closedBall 0 r ∈ 𝓝 x) :
        ∀ᶠ w in 𝓝[≠] x, w ∈ closedBall 0 r).mono
          (fun w hw => by simpa [mem_closedBall] using hw)
    have a : Tendsto (fun w => ∫ y, slope (f y) x w ∂μ) (𝓝[≠] x)
        (𝓝 (∫ y, deriv (f y) x ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence
        (fun _ => 2 * B / (r-‖x‖))
      · filter_upwards [near] with w hw
        simp only [slope_def_module,smul_eq_mul]
        exact (((fi w hw).sub (fi x h.le)).const_mul _).aestronglyMeasurable
      · filter_upwards [near,self_mem_nhdsWithin] with w hw hne
        filter_upwards [hol,fb] with y h1 h2
        have b := TransportFix.dd_disk h (norm_nonneg _) h1 h2 (y:=x) le_rfl hw
        rw [TransportFix.dd_dslope,dslope_of_ne _ (show w ≠ x from hne)] at b
        exact b
      · exact integrable_const _
      · filter_upwards [hol] with y hy
        exact hasDerivAt_iff_tendsto_slope.mp
          (hy.differentiableAt isOpen_ball hx).hasDerivAt
    have d : HasDerivAt (fun z => ∫ y, f y z ∂μ) (∫ y, deriv (f y) x ∂μ) x := by
      apply hasDerivAt_iff_tendsto_slope.mpr
      refine a.congr' ?_
      filter_upwards [near] with w hw
      simp only [slope_def_module,smul_eq_mul]
      rw [integral_const_mul,integral_sub (fi w hw) (fi x h.le)]
    exact d.differentiableAt.differentiableWithinAt
  · intro x hx
    change Tendsto (fun w => ∫ y, f y w ∂μ) (𝓝[closedBall 0 r] x)
      (𝓝 (∫ y, f y x ∂μ))
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (fi w (by simpa [mem_closedBall] using hw)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with w hw
      filter_upwards [fb] with y hy
      exact hy w (by simpa [mem_closedBall] using hw)
    · exact integrable_const _
    · filter_upwards [hol] with y hy
      exact hy.continuousOn_ball x hx

variable {laws : ι → Measure ℂ} [∀ l, IsProbabilityMeasure (laws l)]

omit [Fintype κ] in
theorem Domain.integral_pair (d : s.Domain R)
    (supp : ∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ R)
    (u : ι → Disk R) (bu : ‖u‖ ≤ 1/8) (i j : ι) :
    DiffContOnCl ℂ (fun x => ∫ y, s.pairKernel i j x (node u j y) ∂laws j)
      (ball 0 (40*R)) := by
  let S := closedBall (0:ℂ) (40*R)
  have con : ContinuousOn (fun p : ℂ × ℂ => s.pairKernel i j p.1 p.2) (S ×ˢ S) := by
    intro p hp
    have hx : ‖p.1‖ ≤ 40*R := by simpa [S,mem_closedBall] using hp.1
    have hy : ‖p.2‖ ≤ 40*R := by simpa [S,mem_closedBall] using hp.2
    exact (d.pair_at i j differentiableAt_fst differentiableAt_snd hx hy).continuousAt.continuousWithinAt
  have compact : IsCompact S := isCompact_closedBall _ _
  obtain ⟨B,hB⟩ := (compact.prod compact).exists_bound_of_continuousOn con
  have hy : ∀ᵐ y ∂laws j, ‖node u j y‖ ≤ 40*R := by
    filter_upwards [supp j] with y h
    exact (norm_add_le _ _).trans (by linarith [d.hr,Coupled.size bu j y])
  apply holo_average (f:=fun y x => s.pairKernel i j x (node u j y)) (B:=B)
  · filter_upwards [hy] with y h
    apply holo_of_at
    intro x hx
    exact d.pair_at i j (differentiableAt_id') (differentiableAt_const _) hx h
  · filter_upwards [hy] with y h
    intro x hx
    exact hB (x,node u j y)
      ⟨by simpa [S,mem_closedBall] using hx,by simpa [S,mem_closedBall] using h⟩
  · intro x hx
    apply int_shift d.hr (supp j) u bu j (f:=s.pairKernel i j x)
    intro y hy
    have h : ‖y‖ ≤ 40*R := by simpa [mem_closedBall] using hy
    exact (d.pair_at i j (differentiableAt_const _) differentiableAt_id' hx h).continuousAt.continuousWithinAt

theorem Domain.gradient (d : s.Domain R)
    (supp : ∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ R)
    (u : ι → Disk R) (bu : ‖u‖ ≤ 1/8) (i : ι) :
    DiffContOnCl ℂ (s.gradient laws u i) (ball 0 (40*R)) := by
  unfold FiniteSource.gradient
  apply DiffContOnCl.add
  · apply holo_of_at
    intro x _
    apply DifferentiableAt.add
    · fun_prop
    · apply DifferentiableAt.sum
      intro p _
      unfold num A
      fun_prop
  · refine DiffContOnCl.mk_ball ?_ ?_
    · exact DifferentiableOn.sum fun j _ => (d.integral_pair supp u bu i j).differentiableOn
    · exact continuousOn_finset_sum _ fun j _ => (d.integral_pair supp u bu i j).continuousOn_ball

#print axioms log_sinc_at
#print axioms Domain.pair_at
#print axioms Domain.secant
#print axioms Domain.integral_pair
#print axioms Domain.gradient

end OPAC038.Coupled.FiniteSource

