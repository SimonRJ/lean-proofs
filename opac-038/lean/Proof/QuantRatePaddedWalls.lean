import QuantRatePaddedBound
import QuantRateField
import QuantRateCurvature
import QuantRateWall

/-! Uniform logarithmic estimates on the full padded exterior lists.
These bounds hold before the cost of deleted coordinates is deducted. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem mixed_wall_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (s : Solution a f R) (w : Widths a f R) (x : Circles a),
        let g := s.geometry w
        ∀ i j, i ≠ j → ‖pairing g x (rawInteraction f s.U i j) i j‖ ≤
          (step a.M^2 / (blocks a:ℝ)) * (Real.sqrt (g.records x i).fluct * Real.sqrt (g.records x j).fluct) := by
  obtain ⟨m,H⟩ := fitted_pair_disk R hR
  refine ⟨m,?_⟩
  intro b hm p hp reg s w x g i j ne
  have d := H b hm (Bands.sharp_rank b) p hp reg s.U i j ne
  have e : QuantSeries.Disk g.L (4 * (step b.M^2 / (blocks b:ℝ))) (pairInteraction p s.U i j) := by
    refine ⟨d.analytic,?_⟩
    intro z hz
    refine (d.bound z hz).trans ?_
    rw [mul_comm (32:ℝ),←div_div]
    linarith only [show 0 ≤ step b.M^2 / (blocks b:ℝ) by positivity]
  rw [pairing_mixed]
  exact pairing_bound g x e i j

theorem diagonal_wall_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (s : Solution a f R) (w : Widths a f R) (x : Circles a),
        let g := s.geometry w
        ∀ i, ‖pairing g x (logDisk f s.U i) i i‖ ≤ C * step a.M * (g.records x i).fluct := by
  obtain ⟨T,hT,k,P⟩ := top_displacement_rate R hR
  obtain ⟨L,hL,m,H⟩ := later_displacement_rate R hR
  obtain ⟨n,G⟩ := later_curvature_rate R L hR
  obtain ⟨q,D⟩ := fitted_domain (1000*R) (by linarith)
  obtain ⟨r,A⟩ := gap_depth (by norm_num : (0:ℝ) < 1) 1
  let C := T+2+curvatureCost R L
  have kpos := curvatureCost_pos R hL.le
  have tC : T+2 ≤ C := le_add_of_nonneg_right kpos.le
  have lC : curvatureCost R L ≤ C := le_add_of_nonneg_left (by positivity)
  have cp : 0 < C := kpos.trans_le lC
  refine ⟨C,cp,k+m+n+q+r,?_⟩
  intro b hm p hp reg s w x g i
  have d := D b (by omega) (Bands.sharp_rank b) p hp reg
  have ps := (step_range b).1
  change Fin (b.tail.length+1) at i
  induction i using Fin.cases with
  | zero =>
    refine padded_linear_bound w s.U x (first b) d 0 ?_
    intro z hz
    rw [zero_mul,sub_zero]
    have ht := (P b (by omega) p hp reg s).2
    have gap := A b (by omega) p
    simp only [one_mul,pow_one] at gap
    have t := wall_log_rate hR s.U (first b) d (wall_width_rate hR d gap (first b)) hz
    exact t.trans (by linarith only [ht,mul_le_mul_of_nonneg_right tC (sq_nonneg (step b.M)),
      mul_le_mul_of_nonneg_left (step_sq_le b) cp.le,mul_pos cp ps])
  | succ i =>
    obtain ⟨c,hv,hc,h⟩ := H b (by omega) p hp reg s i
    refine padded_linear_bound w s.U x i.succ d c ?_
    intro z hz
    have t := G b (by omega) p s i c hv hc h z.1 z.2
      (mem_closedBall_zero_iff.mp hz.1) (mem_closedBall_zero_iff.mp hz.2)
    exact t.trans (by linarith only [mul_le_mul_of_nonneg_right lC ps.le,mul_pos cp ps])

theorem wall_rates (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (s : Solution a f R) (w : Widths a f R) (x : Circles a),
        let g := s.geometry w
        (∀ i, ‖pairing g x (logDisk f s.U i) i i‖ ≤ C * step a.M * (g.records x i).fluct) ∧
        (∀ i j, i ≠ j → ‖pairing g x (rawInteraction f s.U i j) i j‖ ≤
          (step a.M^2 / (blocks a:ℝ)) * (Real.sqrt (g.records x i).fluct * Real.sqrt (g.records x j).fluct)) := by
  obtain ⟨m,H⟩ := mixed_wall_rate R hR
  obtain ⟨C,hC,n,G⟩ := diagonal_wall_rate R hR
  refine ⟨C,hC,m+n,?_⟩
  intro b hm p hp reg s w x
  exact ⟨G b (by omega) p hp reg s w x,H b (by omega) p hp reg s w x⟩

#print axioms mixed_wall_rate
#print axioms diagonal_wall_rate
#print axioms wall_rates
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
