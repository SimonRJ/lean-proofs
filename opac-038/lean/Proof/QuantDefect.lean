import FittedSolution

/-! Every deleted coordinate meets at most two ordered rows of pairs.
The bound is uniform in the deletion pattern and counts the diagonal once. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}


theorem defect_sharp (J : Deleted a) (L : LogPairs a)
    (h : ∀ i v q, ‖L i v q‖ ≤ 3/100) :
    ‖defect a J L‖ ≤ (3/50) * Iterated.price (a:=a) J := by
  let B : LogPairs a := fun i v q => (50/3:ℂ) * L i v q
  have e : defect a J B = (50/3:ℂ) * defect a J L := by
    simp only [defect,eraseLog,B,mul_sum,mul_ite,mul_zero]
  have d := defect_le J B (by
    intro i v q _
    dsimp only [B]
    rw [norm_mul,norm_div]
    norm_num
    linarith only [h i v q])
  rw [e,norm_mul,norm_div] at d
  norm_num at d
  linarith only [d]

namespace Solution
variable {R : ℝ} (s : Solution a f R) (w : Widths a f R) (x : Circles a)

theorem saved_defect :
    let g := s.geometry w
    ‖defect a (g.deleted x) (s.pairLogs w x)‖ ≤
      (3/50) * Iterated.price (a:=a) (g.deleted x) := by
  intro g
  exact defect_sharp _ _ (fun i v q =>
    missingLog_sharp w s.U i (g.saved_bound x i v) (g.saved_bound x i q))

theorem saved_correction :
    let g := s.geometry w
    ∀ t : ℝ, ‖Complex.exp (s.slope (first a) * t - defect a (g.deleted x) (s.pairLogs w x))‖ ≤
      exp ((3/50)*Iterated.price (a:=a) (g.deleted x)) := by
  intro g t
  rw [Complex.norm_exp,Complex.sub_re,pure_trace (s.pureSlope _),zero_sub,
    ← Complex.neg_re,Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans (by rw [norm_neg]; exact s.saved_defect w x)

#print axioms saved_defect
#print axioms saved_correction
end Solution
end OPAC038.Torus.Iterated.Fitted.Outside

