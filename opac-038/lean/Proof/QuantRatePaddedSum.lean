import QuantRatePaddedTelescope
import QuantRatePaddedIdentity
import QuantRatePaddedPower
import QuantRateBilinearSaved

/-! The full power remainder and the two wall contributions share the
same empirical lists. A single estimate for the trace-corrected top is
sufficient once the other terms have been summed. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem slices_of_top (R T : ℝ) (hR : 10^6 ≤ R) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (s : Solution a f R) (w : Widths a f R) (x : Circles a),
        let g := s.geometry w
        Saved.paired g x (T * step a.M^2) (first a) (first a)
          (fittedH w s.U x {first a} - fittedH w s.U x ∅ - ((g.Gsq x/2:ℝ):ℂ)) →
        ∃ (P : Index a → ℂ) (E : ℂ),
          (∀ i, ‖P i‖ ≤ C*step a.M*(g.records x i).fluct) ∧
          ‖E‖ ≤ C*step a.M*g.fluctTotal x ∧
          fittedH w s.U x univ + pairSlices (wallSlice w s.U x) (crossSlice w s.U x) univ =
            ((g.Gsq x/2:ℝ):ℂ) + (∑ i, P i) + E := by
  obtain ⟨m,H⟩ := later_uniform R hR
  obtain ⟨n,G⟩ := mixed_uniform R hR
  obtain ⟨W,hW,k,A⟩ := wall_rates R hR
  let L := 20000*(40*R+1)^2
  have lp : 0 ≤ L := by unfold L; positivity
  let C := 1 + T + L + W
  have cp : 1 ≤ C := by unfold C;linarith
  refine ⟨C,zero_lt_one.trans_le cp,m+n+k,?_⟩
  intro b hm p hp reg s w x g top
  have bd := Bands.sharp_rank b
  obtain ⟨diag,mixed⟩ := A b (by omega) p hp reg s w x
  refine telescope g x (fittedH w s.U x) (wallSlice w s.U x) (crossSlice w s.U x)
    ((g.Gsq x/2:ℝ):ℂ) cp (fittedH_empty w s.U x) ?_ ?_ ?_ ?_
  · intro i
    have et : T * step b.M^2 ≤ (C-W) * step b.M :=
      (mul_le_mul_of_nonneg_left (step_sq_le b) hT.le).trans
        (mul_le_mul_of_nonneg_right (by unfold C;linarith) (step_range b).1.le)
    have el : L * step b.M ≤ (C-W) * step b.M :=
      mul_le_mul_of_nonneg_right (by unfold C;linarith) (step_range b).1.le
    have e : ‖fittedH w s.U x {i} - fittedH w s.U x ∅ -
        (if i = first b then ((g.Gsq x/2:ℝ):ℂ) else 0)‖ ≤
        (C-W)*step b.M*(g.records x i).fluct := by
      split
      · rename_i eq
        subst i
        have t := Saved.paired_bound g x top
        rw [Real.mul_self_sqrt (g.records x (first b)).fluct_nn] at t
        exact t.trans (mul_le_mul_of_nonneg_right et (g.records x (first b)).fluct_nn)
      · rename_i ne
        rw [sub_zero]
        have t := Saved.paired_bound g x (H b (by omega) bd p hp reg w s.U x i ne)
        rw [Real.mul_self_sqrt (g.records x i).fluct_nn] at t
        exact t.trans (mul_le_mul_of_nonneg_right el (g.records x i).fluct_nn)
    exact (norm_add_le _ _).trans ((add_le_add e (diag i)).trans_eq (by ring))
  · intro i
    simp [crossSlice]
  · intro i j ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · simp only [crossSlice,if_pos lt,if_neg (not_lt.mpr lt.le),add_zero]
      exact mixed i j ne
    · simp only [crossSlice,if_pos gt,if_neg (not_lt.mpr gt.le),zero_add]
      rw [mul_comm (Real.sqrt (g.records x i).fluct)]
      exact mixed j i ne.symm
  · intro i j I ne hi hj
    exact Saved.paired_bound g x (G b (by omega) bd p hp reg w s.U x i j I ne hi hj)

#print axioms slices_of_top
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
