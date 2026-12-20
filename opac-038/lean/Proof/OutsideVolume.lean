import Assembly

/-!
# Averaging deleted-coordinate volumes with a moving trace

The deleted coordinates need not determine a fixed retained slice. Its
trace may change with every point of an arbitrary probability space.
The final comparison uses a single slice chosen by a mean argument.
-/

noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Compact Compact.Slice

variable {a : Sample} {w v A B : ℝ}
variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure Y} {ν : Measure Z} {F : Y → ℝ} {G : Z → ℝ}


/-- This is an intermediate estimate in the original, unscaled units.
The price w does not yet include the separate Jacobian allowance exp w. -/
structure Control (a : Sample) (w A : ℝ) (μ : Measure Y) (F : Y → ℝ) : Prop where
  nn : ∀ y, 0 ≤ F y
  finite : Integrable F μ
  comparison : ∃ D, CompactComparison a w D A ∧ (∫ y, F y ∂μ) ≤ D

namespace Control

theorem estimate (h : Control a w A μ F) : (∫ y, F y ∂μ) ≤ exp (4*w)*A := by
  obtain ⟨_,c,d⟩ := h.comparison
  exact d.trans c.estimate.2.2

theorem common (hn : ∀ y, 0 ≤ F y) (hi : Integrable F μ) :
    Control a 0 (∫ y, F y ∂μ) μ F :=
  ⟨hn, hi, _, .common (integral_nonneg hn), le_rfl⟩

theorem prod [SFinite μ] [SFinite ν] (h : Control a w A μ F) (k : Control a v B ν G) :
    Control a (w+v) (A*B) (μ.prod ν) (fun z => F z.1 * G z.2) := by
  obtain ⟨_,c,d⟩ := h.comparison
  obtain ⟨_,e,g⟩ := k.comparison
  refine ⟨fun _ => mul_nonneg (h.nn _) (k.nn _),h.finite.mul_prod k.finite,_,c.product e,?_⟩
  rw [integral_prod_mul]
  exact mul_le_mul d g (integral_nonneg k.nn) c.estimate.1

theorem add (h : Control a w A μ F) {K : Y → ℝ} (k : Control a w B μ K) :
    Control a w (A+B) μ (fun y => F y + K y) := by
  obtain ⟨_,c,d⟩ := h.comparison
  obtain ⟨_,e,g⟩ := k.comparison
  refine ⟨fun _ => add_nonneg (h.nn _) (k.nn _), h.finite.add k.finite,_,c.add e,?_⟩
  rw [integral_add h.finite k.finite]
  exact add_le_add d g

theorem scale (h : Control a w A μ F) {c : ℝ} (hc : 0 ≤ c) :
    Control a w (c*A) μ (fun y => c * F y) := by
  obtain ⟨D,b,d⟩ := h.comparison
  have t : CompactComparison a w (c*D) (c*A) := by
    simpa only [zero_add] using (CompactComparison.common (a:=a) hc).product b
  exact ⟨fun y => mul_nonneg hc (h.nn y),h.finite.const_mul c,_,t,by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left d hc⟩

/-- An integrable function attains or exceeds its mean somewhere in
every set of full probability. No compactness of the parameter space
and no continuity of the slice mass are required. -/
theorem witness [IsProbabilityMeasure μ] (hi : Integrable F μ)
    {p : Y → Prop} (hp : ∀ᵐ y ∂μ, p y) :
    ∃ y, p y ∧ (∫ z, F z ∂μ) ≤ F y := by
  let t := ∫ z, F z ∂μ
  by_contra! h
  have big : ∀ᵐ y ∂μ, 0 < t - F y := hp.mono (fun y hy => sub_pos.mpr (h y hy))
  have hc : Integrable (fun _ : Y => t) μ := integrable_const t
  have hz : (∫ y, t-F y ∂μ) = 0 := by
    rw [integral_sub hc hi]
    simp [t]
  have z : (fun y => t-F y) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (big.mono fun _ hx => hx.le) (hc.sub hi)).mp hz
  obtain ⟨y,hpos,he⟩ := (big.and z).exists
  exact hpos.ne' he

/-- A different comparison on every fibre is sufficient. Joint
integrability is a conclusion even when the deleted variables mix
with the retained coordinates through a moving level set. -/
theorem average [IsProbabilityMeasure μ] [SFinite ν] {H : Y × Z → ℝ}
    (hm : AEStronglyMeasurable H (μ.prod ν)) (pos : ∀ x, 0 ≤ H x)
    (fib : ∀ᵐ y ∂μ, Control a w A ν (fun z => H (y,z))) :
    Control a w A (μ.prod ν) H := by
  have hi : Integrable H (μ.prod ν) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨fib.mono (fun y hy => hy.finite),?_⟩
    apply (integrable_const (μ:=μ) (exp (4*w)*A)).mono' hm.norm.integral_prod_right'
    filter_upwards [fib] with y hy
    simp only [Real.norm_of_nonneg (pos _),Real.norm_of_nonneg (integral_nonneg hy.nn)]
    exact hy.estimate
  obtain ⟨y,hy,hx⟩ := witness hi.integral_prod_left fib
  obtain ⟨D,comp,k⟩ := hy.comparison
  refine ⟨pos,hi,D,comp,?_⟩
  rw [integral_prod H hi]
  exact hx.trans k

/-- A pullback on a larger source domain covers the target measure.
Only pointwise control is needed on the source. -/
theorem dominate_map (h : Control a w A μ F)
    (φ : Y → Z) (mφ : AEMeasurable φ μ)
    (cover : ν ≤ Measure.map φ μ)
    (mg : Measurable G) (ng : ∀ z, 0 ≤ G z)
    (bound : ∀ᵐ y ∂μ, G (φ y) ≤ exp w * F y) :
    Integrable G ν ∧ ∃ D, CompactComparison a w D A ∧ (∫ z, G z ∂ν) ≤ exp w * D := by
  have fi : Integrable (G ∘ φ) μ := by
    apply (h.finite.const_mul (exp w)).mono'
      ((mg.comp_aemeasurable mφ).aestronglyMeasurable)
    filter_upwards [bound] with y hy
    simpa only [Function.comp_apply,Real.norm_of_nonneg (ng _)] using hy
  have ig : Integrable G (Measure.map φ μ) :=
    (integrable_map_measure mg.aestronglyMeasurable mφ).mpr fi
  obtain ⟨D,c,v⟩ := h.comparison
  refine ⟨ig.mono_measure cover,D,c,?_⟩
  apply (integral_mono_measure cover (ae_of_all _ ng) ig).trans
  rw [integral_map mφ mg.aestronglyMeasurable]
  apply (integral_mono_ae fi (h.finite.const_mul (exp w)) bound).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left v (exp_pos _).le

end Control

end OPAC038.Torus.Iterated.Fitted.Outside
