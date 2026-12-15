import CoupledKernels

/-!
# Reality and centring of the coupled transport

The projected iteration preserves mirror symmetry, including the analytic
diagonal in the logarithmic integral. We use a closed invariant subspace
of disks, so no separate holomorphy assumption for the mirror transform
is needed. The analytic data for the fitted gradient remain inputs.
-/

noncomputable section
open Filter Topology MeasureTheory Metric
open scoped ComplexConjugate Classical
open OPAC038.TransportFix
namespace OPAC038.Coupled.Reality

def mirror (z : ℂ) := -conj z

@[simp] theorem mirror_norm (z : ℂ) : ‖mirror z‖ = ‖z‖ := by simp [mirror]
@[simp] theorem mirror_zero : mirror 0 = 0 := by simp [mirror]
@[simp] theorem mirror_mirror (z : ℂ) : mirror (mirror z) = z := by simp [mirror]

theorem mirror_cont : Continuous mirror := Complex.continuous_conj.neg
theorem mirror_emb : MeasurableEmbedding mirror :=
  mirror_cont.measurableEmbedding (Function.Involutive.injective mirror_mirror)

variable {R : ℝ} {ν : Measure ℂ} {f : ℂ → ℂ} {ι : Type}

/-- Reflection of a divided difference. The diagonal is included by
taking a limit from the punctured disk, including for atomic laws. -/
theorem dd_mirror {c : ℂ} (hr : 1 ≤ R)
    (hf : Holo R f) (hm : ∀ z, ‖z‖ ≤ 16*R → f (mirror z) = c * conj (f z))
    {x y : ℂ} (hx : ‖x‖ ≤ 16*R) (hy : ‖y‖ ≤ R) :
    dd f (mirror x) (mirror y) = -c * conj (dd f x y) := by
  have away (w : ℂ) (hw : ‖w‖ ≤ 16*R) (ne : w ≠ y) :
      dd f (mirror w) (mirror y) = -c * conj (dd f w y) := by
    have nw : mirror w ≠ mirror y := fun e => ne (mirror_emb.injective e)
    rw [dd,if_neg nw,dd,if_neg ne,hm _ hw,hm _ (by linarith),map_div₀,map_sub,map_sub]
    unfold mirror
    rw [neg_sub_neg,← neg_sub (conj w) (conj y),div_neg]
    ring
  by_cases h : x = y
  · subst x
    have ys : ‖y‖ < 16*R := by linarith
    have hb : y ∈ ball (0:ℂ) (16*R) := by simpa [mem_ball] using ys
    have hm' : mirror y ∈ ball (0:ℂ) (16*R) := by simpa [mem_ball] using ys
    have A : ContinuousAt (fun z => dd f (mirror z) (mirror y)) y :=
      ((dd_holo hf (y:=mirror y) (by simpa using ys)).differentiableAt
        isOpen_ball hm').continuousAt.comp mirror_cont.continuousAt
    have B : ContinuousAt (fun z => -c * conj (dd f z y)) y :=
      continuousAt_const.mul (Complex.continuous_conj.continuousAt.comp
        ((dd_holo hf ys).differentiableAt isOpen_ball hb).continuousAt)
    have ht : Tendsto (fun z => dd f (mirror z) (mirror y)) (𝓝[≠] y)
        (𝓝 (dd f (mirror y) (mirror y))) := A.continuousWithinAt
    refine tendsto_nhds_unique ht (Tendsto.congr' ?_ (B.continuousWithinAt
      (s:={y}ᶜ) : Tendsto _ (𝓝[≠] y) _))
    have nb : ∀ᶠ z in 𝓝[≠] y, z ∈ closedBall (0:ℂ) (16*R) :=
      eventually_nhdsWithin_of_eventually_nhds (closedBall_mem_nhds_of_mem hb)
    filter_upwards [nb,self_mem_nhdsWithin] with z hz hne
    exact (away z (by simpa [mem_closedBall] using hz) hne).symm
  · exact away x hx h

theorem J_mirror (hr : 1 ≤ R) (hs : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (m : MeasurePreserving mirror ν ν)
    (hf : Holo R f) (b : ∀ z, ‖z‖ ≤ 16*R → ‖f z‖ ≤ 1/8)
    (h : ∀ z, ‖z‖ ≤ 16*R → f (mirror z) = mirror (f z))
    {x : ℂ} (hx : ‖x‖ ≤ 16*R) :
    J ν f (mirror x) = conj (J ν f x) := by
  have a (z : ℂ) (hz : ‖z‖ ≤ 16*R) : f (mirror z) = (-1:ℂ) * conj (f z) := by
    simpa [mirror] using h z hz
  unfold J
  rw [← m.integral_comp mirror_emb (fun y => Complex.log (1 + dd f (mirror x) y)),
      ← integral_conj]
  apply integral_congr_ae
  filter_upwards [hs] with y hy
  rw [dd_mirror hr hf a hx hy,neg_neg,one_mul]
  have hl := Complex.log_conj _ (Complex.slitPlane_arg_ne_pi
    (Complex.mem_slitPlane_of_norm_lt_one ((dd_small hr hf b hx hy).trans_lt (by norm_num))))
  simpa only [map_add,map_one] using hl

theorem beta_mirror (hr : 1 ≤ R) (hs : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (m : MeasurePreserving mirror ν ν) (hf : Holo R f)
    (h : ∀ z, ‖z‖ ≤ 16*R → f (mirror z) = conj (f z)) (t : Prop) :
    beta ν t f = mirror (beta ν t f) := by
  unfold beta
  split
  · unfold mirror
    conv_lhs => rw [← m.integral_comp mirror_emb (fun z => dd f z 0)]
    rw [← integral_conj, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    simpa [mirror_zero,mirror] using dd_mirror (c:=1) hr hf
      (fun z hz => by simpa using h z hz) (x:=y) (by linarith) (y:=0) (by simp; linarith)
  · exact mirror_zero.symm

theorem project_mirror (hr : 1 ≤ R) (hs : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (m : MeasurePreserving mirror ν ν) (hf : Holo R f)
    (h : ∀ z, ‖z‖ ≤ 16*R → f (mirror z) = conj (f z)) (t : Prop)
    {x : ℂ} (hx : ‖x‖ ≤ 16*R) :
    project ν t f (mirror x) = mirror (project ν t f x) := by
  have e := dd_mirror (c:=1) hr hf (fun z hz => by simpa using h z hz)
    hx (y:=0) (by simp; linarith)
  rw [mirror_zero,neg_mul,one_mul] at e
  unfold project
  conv_lhs => rw [e,beta_mirror hr hs m hf h t]
  simp [mirror,neg_sub]
  ring


def Symmetric (u : ι → Disk R) : Prop :=
  ∀ l z, ‖z‖ ≤ 16*R → ext (u l) (mirror z) = mirror (ext (u l) z)

def Reflects [Fintype ι] (G : Gradient ι R) : Prop :=
  ∀ u ∈ analyticSet ι R, ‖u‖ ≤ 1/8 → Symmetric u →
    ∀ l z, ‖z‖ ≤ 16*R+1 → G u l (mirror z) = conj (G u l z)

variable [Fintype ι] {laws : ι → Measure ℂ} [∀ l, IsProbabilityMeasure (laws l)]
  {G : Gradient ι R} {a q : ι → ℝ}

theorem sym_closed : IsClosed {u : ι → Disk R | Symmetric u} := by
  have ev (i : ι) (z : ℂ) : Continuous fun u : ι → Disk R => ext (u i) z := by
    apply LipschitzWith.continuous (K:=1)
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simp only [dist_eq_norm,NNReal.coe_one,one_mul]
    exact (ext_sub_norm _ _ _).trans (norm_le_pi_norm (u-v) i)
  simp only [Symmetric,Set.setOf_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_eq (ev l (mirror z)) (mirror_cont.comp (ev l z))

omit [∀ l, IsProbabilityMeasure (laws l)] in
theorem raw_mirror (d : Data laws G a q)
    (m : ∀ i, MeasurePreserving mirror (laws i) (laws i)) (s : Reflects G)
    {u : ι → Disk R} (hu : u ∈ analyticSet ι R) (bu : ‖u‖ ≤ 1/8)
    (ru : Symmetric u) (l : ι) {z : ℂ} (hz : ‖z‖ ≤ 16*R) :
    raw laws G u l (mirror z) = conj (raw laws G u l z) := by
  have g := s u hu bu ru l (z+ext (u l) z)
    ((norm_add_le _ _).trans (by linarith [size bu l z]))
  have j := J_mirror d.radius (d.supp l) (m l) (hu l)
    (fun y _ => size bu l y) (ru l) hz
  unfold raw
  rw [ru l z hz,show mirror z + mirror (ext (u l) z) = mirror (z+ext (u l) z) by
      simp only [mirror,map_add]; ring, g, j]
  have h2 : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  simp [mirror,h2]

theorem iter_mirror (d : Data laws G a q)
    (m : ∀ i, MeasurePreserving mirror (laws i) (laws i)) (s : Reflects G)
    {u : ι → Disk R} (hu : u ∈ analyticSet ι R) (bu : ‖u‖ ≤ 1/8)
    (ru : Symmetric u) (top : ι) : Symmetric (iterate laws top G u) := by
  intro l z hz
  have h := raw_holo d hu bu l
  have qh := project_holo (ν:=laws l) d.radius h (l=top)
  rw [iterate,ext_pack qh (by simpa using hz),ext_pack qh hz]
  exact project_mirror d.radius (d.supp l) (m l) h (fun _ => raw_mirror d m s hu bu ru l) _ hz


/-- The projected solution is reflected and unique in the analytic ball.
The affine slope in every block has zero real part. -/
theorem reflected_solution (d : Data laws G a q)
    (m : ∀ i, MeasurePreserving mirror (laws i) (laws i)) (s : Reflects G)
    (top : ι) {A : ℝ} (pos : 0 ≤ A) (small : A ≤ 1/16) (sizes : ∀ l, a l ≤ A) :
    ∃ u ∈ analyticSet ι R, ‖u‖ ≤ 2*A ∧ Symmetric u ∧ iterate laws top G u = u ∧
      (∀ l, 3 * ‖u l‖ ≤ 4 * (a l + 2*A*q l)) ∧
      (∫ z, ext (u top) z ∂laws top) = 0 ∧
      (∀ l, ∃ b t : ℂ, (l ≠ top → t = 0) ∧ t.re = 0 ∧ ∀ x : ℂ, ‖x‖ ≤ 16*R →
          -(x+ext (u l) x)^2/2 + G u l (x+ext (u l) x) + x^2/2 +
             2*J (laws l) (ext (u l)) x = b + t*x) ∧
      (∀ v ∈ analyticSet ι R, ‖v‖ ≤ 1/8 → iterate laws top G v = v → v = u) := by
  let S := analyticSet ι R ∩ {u : ι → Disk R | Symmetric u}
  have zz : (0 : ι → Disk R) ∈ S := by
    refine ⟨zero_analytic ι R,?_⟩
    intro l z hz
    simp [ext_zero]
  obtain ⟨v,hv,hfix,bv,_,_⟩ := block_fixed_point (iterate laws top G) S
    (1/8) A a q ((analytic_closed ι R).inter sym_closed) zz pos (by linarith) sizes d.gap
    (fun _ hu bu => ⟨iter_holo d top hu.1 bu,iter_mirror d m s hu.1 bu hu.2 top⟩)
    (iter_size d top) (fun _ hu bu _ hw bw l => iter_lip d top hu.1 bu hw.1 bw l)
  obtain ⟨u,hu,bu,refined,trace,eq,uniq⟩ := solve d top pos small sizes
  have vs : ‖v‖ ≤ 1/8 := by linarith
  have uv := uniq v hv.1 vs hfix
  subst v
  refine ⟨u,hu,bu,hv.2,hfix,refined,trace,?_,uniq⟩
  intro l
  refine ⟨-(ext (u l) 0)^2/2 + G u l (ext (u l) 0) + 2*J (laws l) (ext (u l)) 0,
    beta (laws l) (l=top) (raw laws G u l),fun hl => by simp [beta,hl],?_,?_⟩
  · have h := beta_mirror d.radius (d.supp l) (m l) (raw_holo d hu vs l)
      (fun _ => raw_mirror d m s hu vs hv.2 l) (l=top)
    have r := congrArg Complex.re h
    simp only [mirror,Complex.neg_re,Complex.conj_re] at r
    linarith
  · intro x hx
    exact first_variation (ext (u l)) (G u l) (J (laws l) (ext (u l))) _ (eq l x hx)


/-- A common translation in angular variables. The scaling may differ
between the blocks, but the shift in physical angle is the same. -/
def centred (t : ι → ℝ) (top : ι) (u : ι → Disk R) (l : ι) : Disk R :=
  pack R (fun z => ext (u l) z - ↑(t top / t l) * ext (u top) 0)

omit [Fintype ι] in
theorem centred_eq (t : ι → ℝ) (top : ι) {u : ι → Disk R}
    (hu : u ∈ analyticSet ι R) (l : ι) {x : ℂ} (hx : ‖x‖ ≤ 16*R) :
    ext (centred t top u l) x = ext (u l) x - ↑(t top / t l) * ext (u top) 0 :=
  ext_pack ((hu l).sub_const _) hx

theorem centred_bounds {t : ι → ℝ} {top : ι} {u : ι → Disk R}
    (hr : 1 ≤ R) (ht : 0 < t top) (hs : ∀ l, t top ≤ t l)
    (hu : u ∈ analyticSet ι R) (bu : ‖u‖ ≤ 1/8) (ru : Symmetric u) :
    centred t top u ∈ analyticSet ι R ∧ ‖centred t top u‖ ≤ 1/4 ∧
      Symmetric (centred t top u) ∧ ext (centred t top u top) 0 = 0 := by
  have zero : ‖(0:ℂ)‖ ≤ 16*R := by simp; linarith
  have pure : ext (u top) 0 = mirror (ext (u top) 0) := by
    simpa only [mirror_zero] using ru top 0 zero
  refine ⟨fun l => pack_holo ((hu l).sub_const _),?_,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro l
    apply (ContinuousMap.norm_le _ (by norm_num)).mpr
    intro x
    rw [← ext_apply,centred_eq t top hu l (by simpa only [mem_closedBall,dist_zero_right] using x.property)]
    have h : 0 < t l := ht.trans_le (hs l)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos ht h)]
    have d := mul_le_mul_of_nonneg_right ((div_le_one h).mpr (hs l))
      (norm_nonneg (ext (u top) 0))
    linarith [size bu l x,size bu top 0]
  · intro l z hz
    rw [centred_eq t top hu l (by simpa using hz),centred_eq t top hu l hz,ru l z hz]
    conv_lhs => rw [pure]
    simp [mirror]
    <;> ring
  · rw [centred_eq t top hu top zero,div_self ht.ne']
    simp

omit [Fintype ι] in
theorem angular_translation {t : ι → ℝ} {top : ι} {u : ι → Disk R}
    (hu : u ∈ analyticSet ι R) (l : ι) (hl : 0 < t l)
    {x : ℂ} (hx : ‖x‖ ≤ 16*R) :
    (t l : ℂ) * ext (centred t top u l) x =
      (t l : ℂ) * ext (u l) x - (t top : ℂ) * ext (u top) 0 := by
  rw [centred_eq t top hu l hx,Complex.ofReal_div]
  have p : (t l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [mul_sub,← mul_assoc, mul_div_cancel₀ _ p]

#print axioms dd_mirror
#print axioms reflected_solution
#print axioms centred_bounds
#print axioms angular_translation

end OPAC038.Coupled.Reality

