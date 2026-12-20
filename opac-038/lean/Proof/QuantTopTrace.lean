import QuantTopPhase
import ReferenceMoments

/-! The zero displacement has a stronger high-frequency estimate than
an arbitrary small displacement. The top first moment vanishes. Every
other term sees a purely imaginary exponent because the laws are real. -/
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Coupled FittedReference

namespace TopKernel
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem phase_unit (z : ℂ) (hz : z.im = 0) (k : ℕ) (w : ℝ) :
    ‖Complex.exp (Complex.I * (k:ℂ) * (w:ℂ) * z) - 1‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im,hz]
  <;> norm_num

theorem tail_trace (hR : 1 ≤ R) (p : ↥(powers a f)) (j : Index a) :
    ‖∫ z, (fittedSource a f).A p j z ∂laws a R j‖ ≤
      (fittedSource a f).realWeight p j / (fittedSource a f).aligned p * 2 := by
  let s := fittedSource a f
  letI : IsProbabilityMeasure (laws a R j) := prob a hR j
  have h : ∀ᵐ z ∂laws a R j, ‖s.A p j z‖ ≤ s.realWeight p j / s.aligned p * 2 := by
    filter_upwards [support_real (width a j) hR] with z hz
    have eq : (∑ i, s.weight p i) = (s.aligned p:ℂ) := fitted_weight_sum p
    rw [FiniteSource.A,eq,s.weight_real,norm_mul,← Complex.ofReal_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (div_nonneg (s.weight_nonneg p j) (s.aligned_nonneg p))]
    exact mul_le_mul_of_nonneg_left (phase_unit z hz.2 _ _)
      (div_nonneg (s.weight_nonneg p j) (s.aligned_nonneg p))
  simpa using norm_integral_le_of_norm_le_const (μ:=laws a R j) (f:=s.A p j) h

theorem tail_sum (hR : 1 ≤ R) (p : ↥(powers a f)) :
    ‖∑ j ∈ univ.erase (first a), ∫ z, (fittedSource a f).A p j z ∂laws a R j‖ ≤
      (1-ratio p)*2 := by
  let s := fittedSource a f
  have eq : (∑ j ∈ univ.erase (first a), s.realWeight p j) =
      s.aligned p - N a := by
    have t : s.realWeight p (first a) = (N a:ℝ) := by
      change (N a : ℝ)*exp (-(p.val:ℝ) * 0) = _
      simp
    rw [FiniteSource.aligned,← add_sum_erase _ _ (mem_univ (first a)),t,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => tail_trace hR p j)).trans_eq ?_)
  rw [← sum_mul,← sum_div,eq,sub_div,div_self (physical_aligned_pos p).ne']
  rfl

theorem first_trace (hR : 1 ≤ R) (p : ↥(powers a f)) (hp : 0 < phase p)
    (hs : phase p * R ≤ 1) :
    ‖∫ z, (fittedSource a f).A p (first a) z ∂laws a R (first a)‖ ≤
      (phase p*R)^2 := by
  let μ := laws a R (first a)
  letI : IsProbabilityMeasure μ := prob a hR (first a)
  let F := (fittedSource a f).A p (first a)
  let c := (ratio p:ℂ) * (Complex.I * (phase p:ℂ))
  have u : ∀ᵐ z ∂μ, ‖F z - c*z‖ ≤ (phase p*R)^2 := by
    filter_upwards [support a hR (first a)] with z hz
    have b : ‖Complex.I * (phase p:ℂ) * z‖ ≤ phase p*R :=
      (norm_phase hp _).trans_le (mul_le_mul_of_nonneg_left hz hp.le)
    unfold F c
    rw [top_A,mul_assoc (ratio p:ℂ) (Complex.I * (phase p:ℂ)),← mul_sub,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ratio_bounds p).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ratio_bounds p).2).trans
      ((Complex.norm_exp_sub_one_sub_id_le (b.trans hs)).trans
        (pow_le_pow_left₀ (norm_nonneg _) b 2))
  have zi : Integrable (fun z : ℂ => z) μ :=
    (integrable_const (μ:=μ) R).mono' continuous_id.aestronglyMeasurable
      (support a hR (first a))
  have fcont : Continuous F := by unfold F FiniteSource.A; fun_prop
  have di : Integrable (fun z => F z - c*z) μ :=
    (integrable_const (μ:=μ) ((phase p*R)^2)).mono'
      (fcont.sub (continuous_const.mul continuous_id)).aestronglyMeasurable u
  have fi : Integrable F μ := by
    simpa only [Pi.add_def,sub_add_cancel] using di.add (zi.const_mul c)
  have mean : (∫ z, z ∂μ) = 0 := mean_zero (width a (first a)) hR
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun z => F z - c*z) u
  rw [integral_sub fi (zi.const_mul c),integral_const_mul,mean,mul_zero,sub_zero] at h
  simpa using h

theorem trace_zero_decomp (hR : 1 ≤ R) (p : ↥(powers a f)) (hp : 0 < phase p)
    (hs : phase p * R ≤ 1) :
    ‖(fittedSource a f).P (laws a R) (0 : Index a → Disk R) p - 1‖ ≤
      (phase p*R)^2 + (1-ratio p)*2 := by
  simp only [FiniteSource.P,FiniteSource.node,Pi.zero_apply,Coupled.ext_zero,add_zero,add_sub_cancel_left]
  rw [← add_sum_erase _ _ (mem_univ (first a))]
  exact (norm_add_le _ _).trans (add_le_add (first_trace hR p hp hs) (tail_sum hR p))

end TopKernel

theorem trace_zero_high {R ε : ℝ} (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ p : ↥(powers a f), standard a.M < p.val →
        ‖(fittedSource a f).P (laws a R) (0 : Index a → Disk R) p - 1‖ ≤ ε * TopKernel.phase p := by
  have rp : 0 < R := by linarith
  obtain ⟨m₀,H₀⟩ := TopKernel.high_near (show 0 < ε/4 by positivity)
  obtain ⟨m₁,H₁⟩ := top_short_any hR (show 0 < min 1 (ε/(2*R)) by positivity)
  refine ⟨max m₀ m₁,?_⟩
  intro a h _ f hf reg p hi
  have near := H₀ a (by omega) f hf reg p hi
  have small := TopKernel.phase_short rp (H₁ a (by omega) f hf reg) p
  obtain ⟨h1,h2⟩ := le_min_iff.mp small
  have t := TopKernel.phase_pos hf reg p
  refine (TopKernel.trace_zero_decomp hR p t h1).trans ?_
  have l := (le_div_iff₀ (by positivity : 0 < 2*R)).mp h2
  linarith only [mul_le_mul_of_nonneg_right l t.le,(abs_le.mp near).1]

#print axioms TopKernel.first_trace
#print axioms TopKernel.tail_sum
#print axioms trace_zero_high
end OPAC038.Torus.Iterated.Fitted.Outside

