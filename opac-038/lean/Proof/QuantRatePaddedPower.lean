import QuantRatePaddedKernel

/-! The second variations of the power logarithm on the full padded
lists. All masks are admissible. No trace-zero condition is imposed. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

variable (w : Widths a f R) (U : Fields a R) (x : Circles a)

theorem diag_pairing (p : PreparedColumn a f R) (i : Index a) :
    fittedH w U x {i} - fittedH w U x ∅ =
      pairing (w.geom U) x (diagKernel w U x i) i i := by
  rw [diagKernel,pairing_separated _ _ i i _ _ _ (QuantLog.amp_cont w.one U i)
    (QuantLog.amp_cont w.one U i)]
  unfold fittedH
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  have h := trace_safe w U x p ∅ k
  have j := trace_safe w U x p {i} k
  rw [trace_empty] at h
  rw [trace_single] at j
  rw [trace_single,trace_empty,QuantLog.remainder,QuantLog.remainder,add_sub_cancel_left,
    sub_self,sub_self,zero_div,sub_self,mul_zero,sub_zero,
    QuantLog.log_diag (by norm_num : (0:ℝ) < 99/100) h j]
  ring

theorem mixed_pairing (p : PreparedColumn a f R) {i j : Index a} {I : Finset (Index a)}
    (hne : i ≠ j) (hi : i ∉ I) (hj : j ∉ I) :
    Rectangle.inc (fittedH w U x) i (insert j I) - Rectangle.inc (fittedH w U x) i I =
      pairing (w.geom U) x (mixedKernel w U x I i j) i j := by
  have hij : i ∉ insert j I := by simp [hne,hi]
  rw [mixedKernel,pairing_separated _ _ i j _ _ _ (QuantLog.amp_cont w.one U i)
    (QuantLog.amp_cont w.one U j)]
  simp only [Rectangle.inc,fittedH,←sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  have b := trace_safe w U x p (insert i I) k
  have c := trace_safe w U x p (insert j I) k
  have d := trace_safe w U x p (insert i (insert j I)) k
  rw [trace_insert _ _ _ hi] at b
  rw [trace_insert _ _ _ hj] at c
  rw [trace_insert _ _ _ hij,trace_insert _ _ _ hj] at d
  rw [trace_insert _ _ _ hij,trace_insert _ _ _ hj,trace_insert _ _ _ hi,
    ←mul_sub,←mul_sub,←mul_sub,QuantLog.remainder_rectangle _ (by norm_num : (0:ℝ) < 99/100)
      (trace_safe w U x p I k) b c d]
  ring

theorem later_paired (p : PreparedColumn a f R) (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M)
    (reg : Sweep.Regular (index a.u) a.M f) (h40 : (fittedSource a f).Hierarchy (40*R))
    (i : Index a) (hi : i ≠ first a) :
    Saved.paired (w.geom U) x (20000*(40*R+1)^2 * step a.M) i i
      (fittedH w U x {i} - fittedH w U x ∅) := by
  refine ⟨diagKernel w U x i,⟨QuantLog.sep_analytic w.one U i i _,?_⟩,
    diag_pairing w U x p i⟩
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero => exact False.elim (hi rfl)
  | succ i =>
    intro z hz
    exact (QuantLog.later_bound w.one U bd reg h40 i _ (diagCoeff_bound w U x p i.succ)
      z hz).trans_eq (by ring)

theorem later_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (w : Widths a f R) (U : Fields a R) (x : Circles a) (i : Index a), i ≠ first a →
        Saved.paired (w.geom U) x (20000*(40*R+1)^2 * step a.M) i i
          (fittedH w U x {i} - fittedH w U x ∅) := by
  obtain ⟨m,hm⟩ := prepared_uniform R hR
  obtain ⟨n,hn⟩ := fitted_hierarchy (40*R) (by linarith)
  refine ⟨m+n,?_⟩
  intro a h bd f hf reg w U x i hi
  exact later_paired w U x (hm a (by omega) bd f hf reg) bd reg
    (hn a (by omega) bd f hf reg) i hi

theorem mixed_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (w : Widths a f R) (U : Fields a R) (x : Circles a)
        (i j : Index a) (I : Finset (Index a)), i ≠ j → i ∉ I → j ∉ I →
        Saved.paired (w.geom U) x (step a.M^2 / (blocks a:ℝ)) i j
          (Rectangle.inc (fittedH w U x) i (insert j I) - Rectangle.inc (fittedH w U x) i I) := by
  obtain ⟨m,hm⟩ := prepared_uniform R hR
  obtain ⟨n,hn⟩ := fitted_mixed_direct R hR
  refine ⟨m+n,?_⟩
  intro a h bd f hf reg w U x i j I hne hi hj
  have p := hm a (by omega) bd f hf reg
  refine ⟨mixedKernel w U x I i j,⟨QuantLog.sep_analytic w.one U i j _,?_⟩,
    mixed_pairing w U x p hne hi hj⟩
  intro y hy
  exact hn a (by omega) bd f hf reg _ (mixedCoeff_bound w U x p hne hi hj)
    i _ (QuantLog.node_small w.one U i hy.1) j _ (QuantLog.node_small w.one U j hy.2) hne

#print axioms diag_pairing
#print axioms mixed_pairing
#print axioms later_uniform
#print axioms mixed_uniform
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
