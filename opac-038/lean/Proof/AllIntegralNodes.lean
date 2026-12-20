import QuantGap
import ShrinkingProbe

/-! Shrinking the actual angular support. Replacing the recorded
uniform Lipschitz majorant leaves the physical nodes unchanged. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


namespace Widths

variable (w : Widths a f R) (U : Fields a R)

/-- Same input, with the true supremum estimate on the first field. -/
def narrowInput : Angles a :=
  { (w.geom U).D with
    K := topTurns a f / 4
    bound := fun _ y => Cutoff.bound w.ht _
      ((norm_le_pi_norm U.u (first a)).trans U.bound) y }

private theorem small_turn {δ t : ℝ} (ht : 0 < t) (h : t * R ≤ δ/2000)
    (hR : 1 ≤ R) :
    ‖Deformation.turn‖ * (t/4) ≤ δ/1000 := by
  rw [BlockField.turn_size]
  linarith only [h, mul_le_mul_of_nonneg_right Real.pi_le_four ht.le,
    le_mul_of_one_le_right ht.le hR]

theorem narrowBound {δ : ℝ} (lo : 0 < δ) (hi : δ ≤ 1)
    (top : topTurns a f*R ≤ δ/2000)
    (late : ∀ i, laterTurns a widthJ i * R ≤ δ/2000)
    (depth : ∀ i, laterDepth a i ≤ δ/1000) :
    (w.narrowInput U).Shrinks δ := by
  refine ⟨lo.le,hi,?_,?_,small_turn w.ht top w.one,?_⟩
  · intro k
    change ‖Complex.exp (-(0:ℂ)) - 1‖ ≤ _
    simp;positivity
  · intro k
    change ‖((w.contour U).laterBase k.val : ℂ) - 1‖ ≤ _
    rw [BlockContour.laterBase_at]
    let i := (byBlock a k).1
    change ‖Complex.exp (-(laterDepth a i:ℂ)) - 1‖ ≤ _
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hh : Real.exp (-laterDepth a i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (later_pos a i).le)
    rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    linarith only [depth i, Real.add_one_le_exp (-laterDepth a i)]
  · intro k y
    let i := (byBlock a k).1
    have b := Cutoff.bound (w.later i).2.1 _
      ((norm_le_pi_norm U.u i.succ).trans U.bound) y
    exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans
      (small_turn (w.later i).2.1 (late i) w.one)

theorem probeBound {δ : ℝ} (lo : 0 < δ) (hi : δ ≤ 1)
    (top : topTurns a f*R ≤ δ/2000)
    (late : ∀ i, laterTurns a widthJ i * R ≤ δ/2000)
    (depth : ∀ i, laterDepth a i ≤ δ/1000) :
    let g := w.geom U
    let D := g.D.contour (rank_eq a)
    ∀ z ∈ g.core,
      ‖Stage.pair D z - (((rank a.row:ℝ)^2:ℝ):ℂ)‖ ≤ δ^2/3200*(rank a.row:ℝ)^2 := by
  intro g D z hz
  have b := w.narrowBound U lo hi top late depth
  have h : z ∈ (w.narrowInput U).smallBox δ :=
    ⟨fun i => (hz.2.1 i).le.trans top,
      fun k => (hz.2.2 k).le.trans (late (byBlock a k).1)⟩
  have hn := g.D.global_nodes (rank_eq a) (w.first_three U).2.1
  exact probe_error (D.radius z) (D.angle z) (fun i => (hn z i).1)
    ((w.narrowInput U).node_error (rank_eq a) b z h)
end Widths

#print axioms Widths.narrowBound
#print axioms Widths.probeBound
end OPAC038.Torus.Iterated.Fitted.Outside
