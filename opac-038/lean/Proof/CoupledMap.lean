import CoupledSpace
import CoupledBounds

/-! # The projected equation with the exact logarithmic functional -/
noncomputable section
open Filter Topology MeasureTheory Metric
open scoped Classical
open OPAC038.TransportFix
namespace OPAC038.Coupled

variable {R : ℝ} {ν : Measure ℂ} [IsProbabilityMeasure ν]

def beta (ν : Measure ℂ) (top : Prop) (g : ℂ → ℂ) : ℂ :=
  if top then ∫ z, dd g z 0 ∂ν else 0

def project (ν : Measure ℂ) (top : Prop) (g : ℂ → ℂ) (x : ℂ) :=
  dd g x 0 - beta ν top g

omit [IsProbabilityMeasure ν] in
theorem project_holo (hr : 1 ≤ R) {g : ℂ → ℂ} (hg : Holo R g) (top : Prop) :
    Holo R (project ν top g) := by
  exact (dd_holo hg (y := 0) (by rw [norm_zero]; linarith)).sub_const _

theorem project_bound (hr : 1 ≤ R) (supp : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    {g : ℂ → ℂ} (hg : Holo R g) (top : Prop) {D : ℝ}
    (b : ∀ z, ‖z‖ ≤ 16*R → ‖g z‖ ≤ D) {x : ℂ} (hx : ‖x‖ ≤ 16*R) :
    ‖project ν top g x‖ ≤ D/4 := by
  have hp : 0 < 16*R := by linarith
  have hn : 0 ≤ D := (norm_nonneg _).trans (b x hx)
  have h : 4*D / (16*R) ≤ D/4 := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hr hn]
  apply le_trans _ h
  unfold project beta
  split
  · exact projected_H_disk hp hg b ν (supp.mono (fun _ hy => by linarith)) hx
  · rw [sub_zero]
    exact (H_disk hp hg b hx).trans (div_le_div_of_nonneg_right (by linarith) hp.le)

theorem h_integrable (hr : 1 ≤ R) (supp : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    {g : ℂ → ℂ} (hg : Holo R g) : Integrable (fun z => dd g z 0) ν := by
  have hi := dd_integrable (show R < 16*R by linarith) supp hg 0
  simpa only [dd_symm g 0] using hi

theorem project_difference (hr : 1 ≤ R) (supp : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    {g h : ℂ → ℂ} (hg : Holo R g) (hh : Holo R h) (top : Prop) (x : ℂ) :
    project ν top (g-h) x = project ν top g x - project ν top h x := by
  have hz : (0:ℂ) ∈ ball 0 (16*R) := mem_ball_self (by linarith)
  have diff (z : ℂ) : dd (g-h) z 0 = dd g z 0 - dd h z 0 :=
    dd_sub (DiffContOnCl.differentiableAt hg isOpen_ball hz)
      (DiffContOnCl.differentiableAt hh isOpen_ball hz)
  unfold project beta
  simp_rw [diff]
  rw [integral_sub (h_integrable hr supp hg) (h_integrable hr supp hh)]
  split <;> ring

variable {ι : Type} [Fintype ι]

/-- The source gradient G depends on the entire tuple of displacements.
  The unperturbed quadratic and top mean have been removed. -/
abbrev Gradient (ι : Type) (R : ℝ) := (ι → Disk R) → ι → ℂ → ℂ

def raw (ν : ι → Measure ℂ) (G : Gradient ι R) (u : ι → Disk R) (l : ι) (x : ℂ) :=
  -(ext (u l) x)^2/2 + G u l (x + ext (u l) x) + 2 * J (ν l) (ext (u l)) x

def iterate (ν : ι → Measure ℂ) (top : ι) (G : Gradient ι R) (u : ι → Disk R) (l : ι) :=
  pack R (project (ν l) (l = top) (raw ν G u l))

/-- Derivative estimates on G and its block dependence. The exponential
    and double-logarithm contributions are in G. The logarithm of the
    divided difference and the Jacobian are handled in this file. -/
structure Data (ν : ι → Measure ℂ) (G : Gradient ι R) (a q : ι → ℝ) : Prop where
  radius : 1 ≤ R
  supp : ∀ l, ∀ᵐ y ∂ν l, ‖y‖ ≤ R
  gap : ∀ l, 0 ≤ q l ∧ q l ≤ 1/4
  base : ∀ l z, ‖z‖ ≤ 16*R → ‖G 0 l z‖ ≤ 4*a l
  analytic : ∀ u ∈ analyticSet ι R, ‖u‖ ≤ 1/8 →
    ∀ l, DiffContOnCl ℂ (G u l) (ball 0 (16*R+1))
  kernel : ∀ u ∈ analyticSet ι R, ‖u‖ ≤ 1/8 →
    ∀ v ∈ analyticSet ι R, ‖v‖ ≤ 1/8 → ∀ l z w, ‖z‖ ≤ 16*R+1 → ‖w‖ ≤ 16*R+1 →
      ‖G u l z - G v l w‖ ≤ (‖z-w‖+‖u l - v l‖)/8 + q l*‖u-v‖

variable {laws : ι → Measure ℂ} [∀ l, IsProbabilityMeasure (laws l)]
  {G : Gradient ι R} {a q : ι → ℝ}

theorem size {u : ι → Disk R} (bu : ‖u‖ ≤ 1/8) (l : ι) (x : ℂ) :
    ‖ext (u l) x‖ ≤ 1/8 := (ext_norm (u l) x).trans ((norm_le_pi_norm u l).trans bu)

theorem raw_holo (d : Data laws G a q) {u : ι → Disk R}
    (hu : u ∈ analyticSet ι R) (bu : ‖u‖ ≤ 1/8) (l : ι) :
    Holo R (raw laws G u l) := by
  have h := hu l
  have g : DiffContOnCl ℂ (fun z => z + ext (u l) z) (ball 0 (16*R)) :=
    (show DiffContOnCl ℂ (fun z : ℂ => z) (ball 0 (16*R)) from
      differentiable_id.diffContOnCl).add h
  have t := (d.analytic u hu bu l).comp g (by
    intro x hx
    rw [mem_ball,dist_zero_right] at hx ⊢
    exact (norm_add_le _ _).trans_lt (by linarith [size bu l x]))
  have j : DiffContOnCl ℂ (J (laws l) (ext (u l))) (ball 0 (16*R)) :=
    J_holo d.radius (d.supp l) h (fun z _ => size bu l z)
  have w := (((h.smul h).const_smul (-(1:ℂ)/2)).add t).add (j.const_smul (2:ℂ))
  have eq : raw laws G u l = (-(1:ℂ)/2) • (fun z => ext (u l) z • ext (u l) z) +
      (G u l) ∘ (fun z => z + ext (u l) z) + (2:ℂ) • J (laws l) (ext (u l)) := by
    funext z
    simp only [raw,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    ring
  rw [eq]
  exact w

theorem half_square_lip {x y : ℂ} (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    ‖-x^2/2 - -y^2/2‖ ≤ ‖x-y‖ / 8 := by
  rw [show -x^2/2 - -y^2/2 = -(x-y)*(x+y)/2 by ring, norm_div, norm_mul,
    norm_neg,Complex.norm_ofNat]
  have h : ‖x+y‖ ≤ 1/4 := by linarith [norm_add_le x y]
  linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg (x-y))]

theorem raw_lip (d : Data laws G a q) {u v : ι → Disk R}
    (hu : u ∈ analyticSet ι R) (bu : ‖u‖ ≤ 1/8)
    (hv : v ∈ analyticSet ι R) (bv : ‖v‖ ≤ 1/8) (l : ι)
    {x : ℂ} (hx : ‖x‖ ≤ 16*R) :
    ‖raw laws G u l x - raw laws G v l x‖ ≤ ‖u l - v l‖ + q l * ‖u-v‖ := by
  have h := d.kernel u hu bu v hv bv l (x+ext (u l) x) (x+ext (v l) x)
    ((norm_add_le _ _).trans (by linarith [size bu l x]))
    ((norm_add_le _ _).trans (by linarith [size bv l x]))
  rw [add_sub_add_left_eq_sub] at h
  have he := ext_sub_norm (u l) (v l) x
  have hsq := half_square_lip (size bu l x) (size bv l x)
  have j := J_lip d.radius (d.supp l) (hu l) (hv l) (fun z _ => size bu l z)
    (fun z _ => size bv l z) (norm_nonneg (u l - v l))
    (fun z _ => ext_sub_norm (u l) (v l) z) hx
  unfold raw
  rw [add_sub_add_comm,add_sub_add_comm,← mul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  linarith only [h,he,hsq,j,norm_nonneg (u l - v l)]

theorem iter_holo (d : Data laws G a q) (top : ι) {u : ι → Disk R}
    (hu : u ∈ analyticSet ι R) (bu : ‖u‖ ≤ 1/8) :
    iterate laws top G u ∈ analyticSet ι R := by
  intro l
  exact pack_holo (project_holo d.radius (raw_holo d hu bu l) (l=top))

theorem iter_size (d : Data laws G a q) (top : ι) (l : ι) :
    ‖iterate laws top G 0 l‖ ≤ a l := by
  have h0 : (0:ℝ) ≤ 16*R := by linarith [d.radius]
  have ha : 0 ≤ a l := by
    have b := d.base l 0 (by simpa using h0)
    linarith [norm_nonneg (G 0 l 0)]
  have hg := raw_holo d (zero_analytic ι R) (by simp) l
  have b (z : ℂ) (hz : ‖z‖ ≤ 16*R) : ‖raw laws G 0 l z‖ ≤ 4*a l := by
    simpa [raw,ext_zero,J_zero] using d.base l z hz
  apply (ContinuousMap.norm_le _ ha).mpr
  intro x
  rw [iterate,pack_apply (project_holo d.radius hg _)]
  exact (project_bound d.radius (d.supp l) hg _ b (by simpa only [mem_closedBall,dist_zero_right] using x.property)).trans_eq
    (by ring)

theorem iter_lip (d : Data laws G a q) (top : ι) {u v : ι → Disk R}
    (hu : u ∈ analyticSet ι R) (bu : ‖u‖ ≤ 1/8)
    (hv : v ∈ analyticSet ι R) (bv : ‖v‖ ≤ 1/8) (l : ι) :
    ‖iterate laws top G u l - iterate laws top G v l‖ ≤
        ‖u l - v l‖ / 4 + q l*‖u-v‖ := by
  have gu := raw_holo d hu bu l
  have gv := raw_holo d hv bv l
  have q0 := mul_nonneg (d.gap l).1 (norm_nonneg (u-v))
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖iterate laws top G u l x - iterate laws top G v l x‖ ≤ _
  rw [iterate,iterate,pack_apply (project_holo d.radius gu _),
    pack_apply (project_holo d.radius gv _),
    ← project_difference d.radius (d.supp l) gu gv]
  have hb := project_bound d.radius (d.supp l) (DiffContOnCl.sub gu gv) (l=top)
    (D:=‖u l - v l‖ + q l * ‖u-v‖) (fun z hz => raw_lip d hu bu hv bv l hz)
    (x:=(x:ℂ)) (by simpa only [mem_closedBall,dist_zero_right] using x.property)
  exact hb.trans (by linarith only [q0])

/-- The exact projected equation, with a single common normalisation and
    no truncation of the logarithm or the displacement. -/
theorem solve (d : Data laws G a q) (top : ι) {A : ℝ}
    (pos : 0 ≤ A) (small : A ≤ 1/16) (sizes : ∀ l, a l ≤ A) :
    ∃ u ∈ analyticSet ι R, ‖u‖ ≤ 2*A ∧
      (∀ l, 3 * ‖u l‖ ≤ 4 * (a l + 2*A*q l)) ∧
      (∫ z, ext (u top) z ∂laws top) = 0 ∧
      (∀ l x, ‖x‖ ≤ 16*R → ext (u l) x =
         dd (raw laws G u l) x 0 - beta (laws l) (l=top) (raw laws G u l)) ∧
      (∀ v ∈ analyticSet ι R, ‖v‖ ≤ 1/8 → iterate laws top G v = v → v = u) := by
  obtain ⟨u,hu,hfix,bu,refined,unique⟩ := block_fixed_point (iterate laws top G) (analyticSet ι R)
    (1/8) A a q (analytic_closed ι R) (zero_analytic ι R) pos (by linarith) sizes d.gap
    (fun _ hm hb => iter_holo d top hm hb) (iter_size d top)
    (fun _ hu bu _ hv bv l => iter_lip d top hu bu hv bv l)
  have bs : ‖u‖ ≤ 1/8 := by linarith
  have eq (l : ι) (x : ℂ) (hx : ‖x‖ ≤ 16*R) :
      ext (u l) x = project (laws l) (l=top) (raw laws G u l) x := by
    calc
      _ = ext (iterate laws top G u l) x := by rw [hfix]
      _ = _ := ext_pack (project_holo d.radius (raw_holo d hu bs l) _) hx
  refine ⟨u,hu,bu,refined,?_,eq,unique⟩
  refine (integral_congr_ae ?_).trans (projected_mean (laws top) (raw laws G u top)
    (h_integrable d.radius (d.supp top) (raw_holo d hu bs top)))
  filter_upwards [d.supp top] with z hz
  simpa only [project,beta,if_pos rfl] using eq top z (by linarith [d.radius])

#print axioms project_difference
#print axioms raw_holo
#print axioms raw_lip
#print axioms iter_lip
#print axioms solve
end OPAC038.Coupled
