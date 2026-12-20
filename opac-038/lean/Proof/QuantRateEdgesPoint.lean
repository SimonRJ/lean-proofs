import QuantRateEdgesScalar
import QuantRateEdgesQuiet

/-! Every earlier coordinate is an anchor for a later within-block
pair. A short chord costs a fixed constant. Every other chord is
charged to the restricted angular sum on live edges. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn

variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def livePay (k l : Fin (WindowLaw.rank a.row)) :=
  if (k,l) ∈ p.livePairs U x then p.angularGain U x (k,l) else 0

theorem livePay_nn (k l : Fin (WindowLaw.rank a.row)) : 0 ≤ p.livePay U x k l := by
  unfold livePay
  split
  · exact Later.surplus_nonnegative _ _ _ _
  · exact le_rfl

theorem edgeDir_live (small : (32:ℝ)*10^16*Growth.step a.M ≤ 1)
    (i : Fin a.tail.length) (k l : Fin (WindowLaw.rank a.row))
    (hk : (physicalLabel a k).1 = i.succ) :
    ‖p.edgeDir U x k - p.edgeDir U x l‖ / (fittedSource a f).width i.succ ≤
      10^18 * exp (((laterBefore a i:ℝ) / (16 * (laterDim a i:ℝ))) * p.angularGain U x (k,l)) := by
  have ap : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have bp : 0 < (laterDim a i:ℝ) := by exact_mod_cast (laterRank a i).2.1
  have mp : 0 < (a.M:ℝ) := by exact_mod_cast (show 0 < a.M by have := big_M a.S.toSampling; omega)
  have h := EdgePayment.chord_scalar ap bp mp (laterSigma_step a i).1
    (div_nonneg (norm_nonneg (p.edgeDir U x k - p.edgeDir U x l)) (later_pos a i).le)
    (EdgePayment.coeff_large a i small)
    (laterSigma_bounds a i widthJ widthJ_bounds (Bands.sharp_rank a)).2.1
  have eq : ‖(Pairs.angle (p.physicalRadius U x) (p.physicalAngle U x) (k,l)).val - 1‖ =
      ‖p.edgeDir U x k - p.edgeDir U x l‖ := by
    have e := Damping.dist (Damping.directions (p.physicalRadius U x) (p.physicalAngle U x)) k l 1
    simp only [Chord.D,pow_one] at e
    exact e
  rw [div_div,div_pow] at h
  simp only [width_later,angularGain,hk,depth_later,earlierCount,Fin.cons_succ,
    Sweep.surplus,Sweep.V,Sweep.U,eq]
  exact h

theorem edgeDir_bound (small : (32:ℝ)*10^16*Growth.step a.M ≤ 1)
    (d : Severe.Fit a 1 0) (cap : R ≤ exp 100000)
    (i : Fin a.tail.length) (k l : Fin (WindowLaw.rank a.row))
    (hk : (physicalLabel a k).1 = i.succ) (hl : (physicalLabel a l).1 < i.succ) :
    ‖p.edgeDir U x k - p.edgeDir U x l‖ / (fittedSource a f).width i.succ ≤
      8 * exp 100000 * exp (((laterBefore a i:ℝ) / (16 * (laterDim a i:ℝ))) * p.livePay U x k l) := by
  unfold livePay
  split
  · refine (p.edgeDir_live U x small i k l hk).trans ?_
    exact mul_le_mul_of_nonneg_right (EdgePayment.large_constant.trans
      (le_mul_of_one_le_left (exp_pos _).le (by norm_num))) (exp_pos _).le
  · rename_i h
    rw [mul_zero,exp_zero,mul_one,div_le_iff₀ (p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le _))]
    exact (p.edgeDir_quiet U x d i k l hk hl h).trans
      (mul_le_mul_of_nonneg_right (by linarith only [cap])
        (p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le _)).le)

theorem edgeDir_node (k : Fin (WindowLaw.rank a.row)) :
    p.physicalNode U x k =
      (exp (-p.labelExponent U x (physicalLabel a k)):ℂ) * p.edgeDir U x k := by
  rw [← physicalNode_norm]
  change p.physicalNode U x k = (‖p.physicalNode U x k‖:ℂ) *
    (p.physicalNode U x k / (‖p.physicalNode U x k‖:ℂ))
  have hn : p.physicalNode U x k ≠ 0 := Damping.nz _ _ _
  rw [mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hn : (‖p.physicalNode U x k‖:ℂ) ≠ 0)]

theorem edgeDir_radial (i : Fin a.tail.length) (k l : Fin (WindowLaw.rank a.row))
    (hk : (physicalLabel a k).1 = i.succ) (hl : (physicalLabel a l).1 = i.succ) :
    ‖1 - p.physicalNode U x k / p.physicalNode U x l‖ ≤
      2*(fittedSource a f).width i.succ + ‖p.edgeDir U x k - p.edgeDir U x l‖ := by
  let s := fittedSource a f
  have e (j : Fin (WindowLaw.rank a.row)) (hj : (physicalLabel a j).1 = i.succ) :
      |p.labelExponent U x (physicalLabel a j) - s.depth i.succ| ≤ s.width i.succ / 4 := by
    rw [← hj]
    exact p.exponent_bound U x _ _
  have hp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i.succ)
  have hw : s.width i.succ ≤ 1 := by
    exact (le_mul_of_one_le_right hp.le p.safe.widths.one).trans
      ((p.safe.widths.rad_cap _).trans (by norm_num))
  rw [p.edgeDir_node U x k,p.edgeDir_node U x l]
  refine EdgePayment.chord_radial ?_ hw (p.edgeDir_unit U x k) (p.edgeDir_unit U x l)
  have a₀ := abs_le.mp (e k hk)
  have a₁ := abs_le.mp (e l hl)
  apply abs_le.mpr
  constructor <;> linarith only [a₀,a₁,hp]

#print axioms edgeDir_bound
#print axioms edgeDir_radial
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
