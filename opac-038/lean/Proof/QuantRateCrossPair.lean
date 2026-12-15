import QuantRateCross
import QuantPairGradient

/-! On the full complex disk the angular widths are smaller than every
fixed inverse power of log M. For the top this follows by comparison
with the first later block, which always exists. -/
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments WindowLaw Coupled Spin FittedReference

theorem fitted_sine_decay (n : ℕ) (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        ∀ (i : Index a) (x y : ℂ), ‖x‖ ≤ 40*R → ‖y‖ ≤ 40*R →
          ‖s.sineLog i x y‖ ≤ 1/(256*(Saddle.T a.M)^n) := by
  obtain ⟨m,H⟩ := fitted_domain R hR
  obtain ⟨k,G⟩ := gap_depth (by norm_num : (0:ℝ) < 1024) n
  refine ⟨m+k,?_⟩
  intro a am bd f hf reg s i x y hx hy
  have d : s.Domain R := H a (by omega) bd f hf reg
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have aux : ∃ j : Index a, j ≠ s.top ∧ s.width i ≤ s.width j := by
    by_cases h : i = s.top
    · have t : a.tail = second a.M :: a.L := by
        simp [Sample.tail,Sample.fittedPlan,plan,Heights.shape]
      let u : Fin a.tail.length := ⟨0,by rw [t]; simp⟩
      exact ⟨u.succ,Fin.succ_ne_zero _,h.symm ▸ d.ord u.succ⟩
    exact ⟨i,h,le_rfl⟩
  obtain ⟨j,nj,wi⟩ := aux
  have iw := (mul_le_mul_of_nonneg_right wi (by linarith : 0 ≤ 16*(4*R)+1)).trans (d.later j nj)
  let t := (s.width i:ℂ)*(x-y)/2
  have bt : ‖t‖ ≤ s.depth j/8 := by
    unfold t
    rw [norm_div,Complex.norm_ofNat,mul_sub]
    linarith only [d.part i hx,d.part i hy,iw,norm_sub_le ((s.width i:ℂ)*x) ((s.width i:ℂ)*y)]
  have ht : ‖t‖ ≤ 1/100 := d.sine_small i hx hy
  have e : ‖s.sineLog i x y‖ ≤ 2*‖t‖ := by
    change ‖if t=0 then (0:ℂ) else Complex.log (Complex.sin t / t)‖ ≤ _
    split
    · rw [norm_zero];positivity
    · rename_i hn
      have q := FiniteSource.sine_ratio_close ht hn
      have h := Complex.norm_log_one_add_half_le_self (q.trans (by linarith : ‖t‖ ≤ 1/2))
      rw [add_sub_cancel] at h
      linarith only [h,q,norm_nonneg t]
  rw [le_div_iff₀ (by positivity)]
  have g : 1024 * Saddle.T a.M^n * s.depth j ≤ 1 := G a (by omega) f j
  linarith only [g,mul_le_mul_of_nonneg_right (e.trans (mul_le_mul_of_nonneg_left bt
    (by norm_num : (0:ℝ) ≤ 2))) (pow_nonneg tp.le n)]

theorem fitted_pair_rest_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (i : Index a) (z : ℂ), ‖z‖ ≤ 40*R → ∀ (j : Index a) (y : ℂ), ‖y‖ ≤ 40*R →
          ‖(fittedSource a f).pairRest i j z y‖ ≤
            if i=j then step a.M^2/64 else step a.M^2/(64*(blocks a:ℝ)) := by
  obtain ⟨m,H⟩ := fitted_sine_decay 2 R hR
  obtain ⟨n,G⟩ := fitted_pair_decay R hR
  refine ⟨m+n,?_⟩
  intro a am bd f hf reg i z hz j y hy
  split
  · rename_i eq
    subst j
    let s := fittedSource a f
    have e : s.pairRest i i z y = 2*(s.sineLog i z y - s.sineLog i 0 y) := by
      simp [FiniteSource.pairRest,FiniteSource.pairKernel,FiniteSource.pairLead]
      ring
    rw [e,norm_mul,Complex.norm_ofNat]
    have h := H a (by omega) bd f hf reg i
    have p := add_le_add (h z y hz hy) (h 0 y (by rw [norm_zero]; linarith) hy)
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans p) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [show 1/(256*(Saddle.T a.M)^2) = (1/(Saddle.T a.M)^2)/256 by rw [mul_comm (256:ℝ), ←div_div]]
    linarith only [inverse_T_sq a]
  · exact G a (by omega) bd f hf reg i j (by assumption) z y hz hy

theorem fitted_pair_gradient_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (i : Index a) (z : ℂ), ‖z‖ ≤ 40*R →
          let s := fittedSource a f
          ‖(∑ j, ∫ y, s.pairKernel i j z (FiniteSource.node (0 : Index a → Disk R) j y)
            ∂laws a R j) - fittedPairMain a i z‖ ≤ step a.M^2/32 := by
  obtain ⟨m₀,H₀⟩ := fitted_domain R hR
  obtain ⟨m₁,H₁⟩ := fitted_pair_rest_rate R hR
  refine ⟨max m₀ m₁,?_⟩
  intro a ha bd p hp reg i z hz s
  obtain ⟨h,k⟩ := max_le_iff.mp ha
  have d := H₀ a h bd p hp reg
  have hr := d.hr
  letI : ∀ l, IsProbabilityMeasure (laws a R l) := prob a hr
  rw [← fitted_pair_lead a p i z,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have b (j : Index a) :
      ‖(∫ y, s.pairKernel i j z (FiniteSource.node (0 : Index a → Disk R) j y) ∂laws a R j)
        - s.pairLead i j z‖ ≤ (if i=j then step a.M^2/64 else 0) + step a.M^2/(64*(blocks a:ℝ)) := by
    rw [fitted_pair_mean d i j hz]
    have pt : ∀ᵐ y ∂laws a R j, ‖s.pairRest i j z y‖ ≤
        (if i=j then step a.M^2/64 else 0) + step a.M^2/(64*(blocks a:ℝ)) := by
      filter_upwards [support a hr j] with y hy
      refine (H₁ a k bd p hp reg i z hz j y (by linarith)).trans ?_
      split <;> simp
      positivity
    simpa using norm_integral_le_of_norm_le_const (μ:=laws a R j)
      (f:=fun y => s.pairRest i j z y) pt
  refine (Finset.sum_le_sum (fun j _ => b j)).trans ?_
  have bp : 0 < (blocks a:ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (first a).isLt : 0 < blocks a)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change step a.M^2/64 + (blocks a:ℝ) * (step a.M^2/(64 * (blocks a:ℝ))) ≤ step a.M^2/32
  rw [show (blocks a:ℝ)*(step a.M^2/(64*(blocks a:ℝ)))=step a.M^2/64 by field_simp;ring]
  ring_nf
  exact le_rfl

theorem fitted_pair_gradient_top (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ z : ℂ, ‖z‖ ≤ 40*R →
          let s := fittedSource a f
          ‖∑ j, ∫ y, s.pairKernel (first a) j z (FiniteSource.node (0 : Index a → Disk R) j y)
            ∂laws a R j‖ ≤ step a.M^2/32 := by
  obtain ⟨m,H⟩ := fitted_pair_gradient_rate R hR
  refine ⟨m,?_⟩
  intro a am bd f hf reg z hz
  simpa only [fittedPairMain_first,sub_zero] using H a am bd f hf reg (first a) z hz

#print axioms fitted_sine_decay
#print axioms fitted_pair_rest_rate
#print axioms fitted_pair_gradient_rate
#print axioms fitted_pair_gradient_top
end OPAC038.Torus.Iterated.Fitted.Outside
