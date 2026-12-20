import QuantLogMask
import PhysicalTrace
import FittedConstruction

/-! Instantiation with the fitted finite power source. Every mask is a
sum of physical blocks and reference blocks. The real part of its trace
is at least 99/100 uniformly, even at clipped or repeated entries. -/
noncomputable section
open MeasureTheory Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Compact.Powers Compact.Slice Outside.FittedReference Coupled
open Outside (Fields fittedSource fitted_size_pos fittedNode PreparedColumn)

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

abbrev Labels (a : Sample) (f : ℕ → ℕ) := ↥(Outside.powers a f)

def baseTrace (f : ℕ → ℕ) (U : Fields a R) (p : Labels a f) :=
  (fittedSource a f).P (laws a R) U.u p

def amp (f : ℕ → ℕ) (U : Fields a R) (i : Block a) (p : Labels a f) (y : ℂ) :=
  (fittedSource a f).A p i (FiniteSource.node U.u i y) / (a.fittedPlan.ks.get i : ℂ)

def count (a : Sample) (f : ℕ → ℕ) (p : Labels a f) : ℂ :=
  (fittedSource a f).multiplicity p

def fittedH (f : ℕ → ℕ) (U : Fields a R) : Functional a :=
  powers R (count a f) (baseTrace f U) (amp f U)

theorem amp_analytic (hR : 1 ≤ R) (U : Fields a R) (i : Block a) (p : Labels a f) :
    AnalyticOnNhd ℂ (amp f U i p) (closedBall 0 (4*R)) := by
  have h : DifferentiableOn ℂ (amp f U i p) (ball 0 (16*R)) := by
    have hu := (U.holo i).differentiableOn
    unfold amp FiniteSource.A FiniteSource.node
    exact (differentiableOn_const _).mul
      (((differentiableOn_const _).mul (differentiableOn_id.add hu)).cexp.sub
        (differentiableOn_const _)) |>.div_const _
  exact (h.analyticOnNhd isOpen_ball).mono
    (closedBall_subset_ball (by linarith : 4*R < 16*R))

theorem amp_cont (hR : 1 ≤ R) (U : Fields a R) (i : Block a) (p : Labels a f) :
    ContinuousOn (amp f U i p) (closedBall 0 R) :=
  (amp_analytic hR U i p).continuousOn.mono (closedBall_subset_closedBall (by linarith))

theorem list_size (i : Block a) (x : Coord a i) :
    (full i x).n = a.fittedPlan.ks.get i := by
  rw [full_size,Outside.width_eq]

def grid (R : ℝ) (i : Block a) (x : Coord a i) (j : Fin (a.fittedPlan.ks.get i)) : ℂ :=
  clip R ((full i x).points (finCongr (list_size i x).symm j))

theorem grid_bound (hR : 1 ≤ R) (i : Block a) (x : Coord a i)
    (j : Fin (a.fittedPlan.ks.get i)) : ‖grid R i x j‖ ≤ R := by
  rw [grid,Complex.norm_real,Real.norm_eq_abs]
  exact clip_limit (by linarith) _

def empirical (f : ℕ → ℕ) (U : Fields a R) (i : Block a) (x : Coord a i) (p : Labels a f) :=
  ((∑ j, (fittedNode f U i (grid R i x j))^p.val) - (fittedSource a f).weight p i) /
    ((fittedSource a f).aligned p : ℂ)

def expected (f : ℕ → ℕ) (U : Fields a R) (i : Block a) (p : Labels a f) :=
  ∫ y, (fittedSource a f).A p i (FiniteSource.node U.u i y) ∂laws a R i

theorem drift_amp (hR : 1 ≤ R) (U : Fields a R) (i : Block a) (x : Coord a i) (p : Labels a f) :
    drift R i x (amp f U i p) = empirical f U i x p - expected f U i p := by
  have ne : (a.fittedPlan.ks.get i:ℂ) ≠ 0 := by exact_mod_cast (fitted_size_pos a i).ne'
  rw [drift_eq hR _ _ (amp_cont hR U i p)]
  congr 1
  · have eq : (∑ k, amp f U i p (clip R ((full i x).points k))) =
        ∑ j, amp f U i p (grid R i x j) := by
      exact (Equiv.sum_comp (finCongr (list_size i x).symm)
        (fun k => amp f U i p (clip R ((full i x).points k)))).symm
    rw [eq]
    unfold amp empirical
    rw [← sum_div,← Outside.physical_block_identity p U i (grid R i x),mul_div_cancel_left₀ _ ne]
  · unfold amp expected
    rw [list_size,integral_div,mul_div_cancel₀ _ ne]

theorem trace_mask (hR : 1 ≤ R) (U : Fields a R) (I : Finset (Block a)) (z : Product a)
    (p : Labels a f) : traceAt R (baseTrace f U) (amp f U) I z p =
      1 + ∑ i, if i ∈ I then empirical f U i (z i) p else expected f U i p := by
  have he : baseTrace f U p = 1 + ∑ i, expected f U i p := rfl
  have e : (univ.filter (fun i : Block a => i ∈ I)) = I := by ext; simp
  unfold traceAt
  rw [he,add_assoc]
  congr 1
  conv_lhs =>
    arg 2
    rw [← e,sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [drift_amp hR]
  split <;> ring

theorem trace_all (hR : 1 ≤ R) (U : Fields a R) (z : Product a) (p : Labels a f) :
    traceAt R (baseTrace f U) (amp f U) univ z p =
      (∑ i, ∑ j, (fittedNode f U i (grid R i (z i) j))^p.val) /
        ((fittedSource a f).aligned p : ℂ) := by
  have ne : ((fittedSource a f).aligned p : ℂ) ≠ 0 := by
    exact_mod_cast (Outside.physical_aligned_pos p).ne'
  simp only [trace_mask hR,mem_univ,if_true,empirical,← sum_div,sum_sub_distrib,
    Outside.fitted_weight_sum,sub_div,div_self ne,add_sub_cancel]

theorem trace_cost (hR : 1 ≤ R) (U : Fields a R) (I : Finset (Block a)) (z : Product a)
    (p : Labels a f) : ‖traceAt R (baseTrace f U) (amp f U) I z p - 1‖ ≤
      ∑ i, (fittedSource a f).traceCost R p i := by
  rw [trace_mask hR,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  split
  · exact Outside.physical_block_cost p U i _ (grid_bound hR i (z i))
  · haveI := prob a hR i
    have b := (support a hR i).mono (fun y hy => Outside.entry_trace_cost p U i hy)
    simpa only [expected,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=laws a R i)
        (f:=fun y => (fittedSource a f).A p i (FiniteSource.node U.u i y)) b

theorem fitted_safe (hR : 1 ≤ R) (U : Fields a R) (hc : PreparedColumn a f R) :
    Safe R (99/100) (baseTrace f U) (amp f U) := by
  intro I z p
  have h := (Complex.abs_re_le_norm _).trans ((trace_cost hR U I z p).trans (hc.cost p))
  rw [Complex.sub_re,Complex.one_re] at h
  linarith only [(abs_le.mp h).1]

#print axioms amp_analytic
#print axioms trace_all
#print axioms fitted_safe
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
