import QuantGap
import QuantRateEdgesQuiet

/- A quiet earlier endpoint has angular displacement and radial displacement
small compared with every following block depth, after any fixed logarithmic loss. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def quietScale (a : Sample) (f : ℕ → ℕ) (R : ℝ) (j : Index a) :=
  (if j = first a then (a.M:ℝ)^(-(9:ℝ)/10) else (fittedSource a f).depth j) +
    4*R*(fittedSource a f).width j

theorem quiet_scale_gap (hR : 1 ≤ R) {B : ℝ} (hB : 0 < B) (n : ℕ) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
    Sweep.Regular (index a.u) a.M f → ∀ (i : Fin a.tail.length) (j : Index a), j < i.succ →
      B*Saddle.T a.M^n*quietScale a f R j ≤ laterDepth a i := by
  have rp : 0 < R := by linarith
  obtain ⟨m₁,h₁⟩ := fitted_gap (show 0 < 8*R*B by positivity) n
  obtain ⟨m₂,h₂⟩ := gap_poly (show 0 < 2*B by positivity) n
  refine ⟨m₁+m₂,?_⟩
  intro a am f hf reg i j lt
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have b := h₁ a (by omega) f hf reg j i.succ lt
  rw [depth_later] at b
  have b₁ := (mul_le_mul_of_nonneg_left (le_abs_self ((fittedSource a f).width j))
    (show 0 ≤ 8*R*B*Saddle.T a.M^n by positivity)).trans b.1
  have b₂ : 2*B*Saddle.T a.M^n*
      (if j = first a then (a.M:ℝ)^(-(9:ℝ)/10) else (fittedSource a f).depth j) ≤
        laterDepth a i := by
    split
    · have mo : 1 ≤ (a.M:ℝ) := by
        exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling; omega)
      have t := mul_le_mul_of_nonneg_right (h₂ a (by omega))
        (show 0 ≤ (a.M:ℝ)^(-(9:ℝ)/10) by positivity)
      rw [←Real.rpow_add (by linarith : 0 < (a.M:ℝ))] at t
      refine t.trans (le_trans ?_ (Saddle.radii (L:=a.tail.length) (l:=i.val+1) mo
        (by omega) i.isLt).1)
      apply Real.rpow_le_rpow_of_exponent_le mo
      have len : 1 ≤ (a.tail.length:ℝ) := by exact_mod_cast (show 1 ≤ a.tail.length by have := i.isLt; omega)
      have v : 1 / (3*((a.tail.length:ℝ)+1)) ≤ 1/6 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith only [v]
    · refine le_trans ?_ b.2
      have v := mul_le_mul_of_nonneg_right hR
        (mul_nonneg (show 0 ≤ B*Saddle.T a.M^n by positivity) (separation_all a f i j lt).1)
      linarith only [v,mul_nonneg (show 0 ≤ B*Saddle.T a.M^n by positivity)
        (separation_all a f i j lt).1]
  unfold quietScale
  linarith only [b₁,b₂]

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem quiet_endpoint (k : Fin (rank a.row)) (hh : ¬p.activeEarlier U x k) :
    ‖(Damping.directions (p.physicalRadius U x) (p.physicalAngle U x) k).val -
      (Damping.directions (p.savedRadius U x) (0:T (rank a.row)) k).val‖ ≤
      quietScale a f R (physicalLabel a k).1 := by
  have tri := dist_triangle (Damping.directions (p.physicalRadius U x) (p.physicalAngle U x) k).val
    (p.commonPhase U x) (Damping.directions (p.savedRadius U x) (0:T (rank a.row)) k).val
  simp only [dist_eq_norm] at tri
  unfold quietScale
  refine tri.trans (add_le_add ?_ ?_)
  · simp only [activeEarlier,p.edgeDir_deg] at hh
    change ‖p.edgeDir U x k - Severe.centre (p.safe.widths.geom U) x‖ ≤ _
    split at hh
    · rw [if_pos (by assumption)]; exact le_of_not_gt hh
    · rw [if_neg (by assumption)]; exact (lt_of_not_ge hh).le
  · rw [norm_sub_rev]
    simp only [Damping.directions,p.saved_node,savedPhysicalNode]
    exact EdgePayment.kept_chord U p.safe.widths _ _ _
      ((p.safe.widths.geom U).saved_bound x _ _) (p.phase_unit U x)

theorem quiet_radial (k : NameAt a) :
    |p.labelExponent U x k - p.savedExponent U x k| ≤ quietScale a f R k.1 := by
  refine (p.radialShift_bound U x k).trans ?_
  have n : 0 ≤ (fittedSource a f).depth k.1 := by
    have h (j : Index a) : 0 ≤ (fittedSource a f).depth j := by
      change Fin (a.tail.length+1) at j
      induction j using Fin.cases with
      | zero => exact le_rfl
      | succ i => rw [depth_later]; exact (later_pos a i).le
    exact h _
  have w := (p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le k.1)).le
  have v := mul_le_mul_of_nonneg_right p.safe.widths.one w
  unfold quietScale
  split
  · linarith only [w,v,show 0 ≤ (a.M:ℝ)^(-(9:ℝ)/10) by positivity]
  · linarith only [w,v,n]

#print axioms quiet_endpoint
#print axioms quiet_radial
end PreparedColumn
#print axioms quiet_scale_gap
end OPAC038.Torus.Iterated.Fitted.Outside
