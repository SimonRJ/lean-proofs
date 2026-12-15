import QuantRatePaddedTail
import QuantRatePaddedCoeffScalar

/-! High frequencies of the top block have diagonal Taylor coefficient
close to −1/2, uniformly in the exterior deletion geometry. The two
endpoints use independent bounds for the reference and saved lists. -/
noncomputable section
open MeasureTheory Finset Metric Real
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference TopKernel
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem high_first_A (hR : 10^6 ≤ R) (U : Fields a R) (p : QuantLog.Labels a f)
    (hp : 0 < phase p) (hs : phase p * (40*R) ≤ step a.M^2)
    {y : ℂ} (hy : ‖y‖ ≤ R) :
    ‖(fittedSource a f).A p (first a) (FiniteSource.node U.u (first a) y)‖ ≤ 2*step a.M^2 := by
  have n : ‖FiniteSource.node U.u (first a) y‖ ≤ 40*R := by
    have b := (Coupled.ext_norm (U.u (first a)) y).trans
      ((norm_le_pi_norm U.u (first a)).trans U.bound)
    exact (norm_add_le _ _).trans (by linarith only [hR,hy,b])
  have h := (norm_phase hp _).trans_le ((mul_le_mul_of_nonneg_left n hp.le).trans hs)
  obtain ⟨sp,sm⟩ := step_small (Saddle.initial a.h) a.S.toSampling
  have s1 : step a.M ≤ 1 := by linarith only [sm]
  have s2 : step a.M^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ sp.le s1 2
  rw [top_A,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ratio_bounds p).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ratio_bounds p).2).trans
    ((Complex.norm_exp_sub_one_le (h.trans s2)).trans (mul_le_mul_of_nonneg_left h (by norm_num)))

theorem high_endpoints (w : Widths a f R) (U : Fields a R) (x : Circles a)
    (h : (fittedSource a f).Hierarchy (40*R)) (p : QuantLog.Labels a f)
    (hk : standard a.M < p.val) (hp : 0 < phase p)
    (hs : phase p * (40*R) ≤ step a.M^2) :
    ‖QuantLog.baseTrace f U p - 1‖ ≤ 10 * step a.M^2 ∧
    ‖QuantLog.baseTrace f U p +
      drift (w.geom U) x (first a) (QuantLog.amp f U (first a) p) - 1‖ ≤ 10 * step a.M^2 := by
  haveI := prob a w.one (first a)
  have b : ‖QuantLog.expected f U (first a) p‖ ≤ 2*step a.M^2 := by
    have v := (support a w.one (first a)).mono (fun _ hy => high_first_A w.large U p hp hs hy)
    simpa only [QuantLog.expected,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=laws a R (first a))
        (f:=fun y => (fittedSource a f).A p (first a) (FiniteSource.node U.u (first a) y)) v
  have c : ‖empirical w U x (first a) p‖ ≤ 2*step a.M^2 := by
    apply le_of_mul_le_mul_left _
      (show 0 < (a.fittedPlan.ks.get (first a):ℝ) by exact_mod_cast fitted_size_pos a (first a))
    rw [← Complex.norm_natCast,← norm_mul,empirical,physical_block_identity]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun v _ =>
      high_first_A w.large U p hp hs ((w.geom U).saved_bound x (first a) v))).trans_eq ?_)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Complex.norm_natCast]
  let T := ∑ j ∈ univ.erase (first a), QuantLog.expected f U j p
  have ht : ‖T‖ ≤ 4 * step a.M^2 := tail_step_sq w.large h U p hk
  have e : QuantLog.baseTrace f U p = 1 + (QuantLog.expected f U (first a) p + T) := by
    change 1 + ∑ j, QuantLog.expected f U j p = _
    rw [← add_sum_erase _ _ (mem_univ (first a))]
  rw [e,drift_amp,add_sub_cancel_left,show
    1 + (QuantLog.expected f U (first a) p + T) +
        (empirical w U x (first a) p - QuantLog.expected f U (first a) p) - 1 =
      empirical w U x (first a) p + T by ring]
  constructor
  · exact (norm_add_le _ _).trans ((add_le_add b ht).trans (by linarith only [sq_nonneg (step a.M)]))
  · exact (norm_add_le _ _).trans ((add_le_add c ht).trans (by linarith only [sq_nonneg (step a.M)]))

theorem diagCoeff_high (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (w : Widths a f R) (U : Fields a R) (x : Circles a) (p : ↥(powers a f)),
      standard a.M < p.val →
       ‖QuantLog.diagCoeff (QuantLog.baseTrace f U p)
         (drift (w.geom U) x (first a) (QuantLog.amp f U (first a) p)) + 1/2‖ ≤
         100*step a.M^2 := by
  obtain ⟨m,hm⟩ := prepared_uniform R hR
  obtain ⟨n,hn⟩ := fitted_hierarchy (40*R) (by linarith)
  obtain ⟨l,hl⟩ := QuantLog.phase_step_sq (40*R) (by linarith)
  refine ⟨m+n+l,?_⟩
  intro a am bd f hf reg w U x p hk
  have h := hm a (by omega) bd f hf reg
  have b := trace_safe w U x h ∅ p
  have c := trace_safe w U x h {first a} p
  rw [trace_empty] at b
  rw [trace_single] at c
  obtain ⟨u,v⟩ := high_endpoints w U x (hn a (by omega) bd f hf reg) p hk
    (phase_pos hf reg p) (hl a (by omega) f hf reg p)
  exact (QuantLog.diagCoeff_close b c u v).trans_eq (by ring)

#print axioms high_endpoints
#print axioms diagCoeff_high
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
