import ShiftPaid
import ShiftFar

/-!
# A simultaneous bound for displaced and distant top labels

On the narrow part of a fitted frame retain the extra high-frequency
saving for every discarded point with |X| ≥ 1/M. This term survives
restoration of the two radial means and absorption of the degree error.
-/
noncomputable section
open MeasureTheory Real Finset UnitAddTorus
namespace OPAC038.Shift.Frame
open Torus Tilt Tilt.Sweep Tilt.Moments Tilt.Growth Tilt.Layout Outlier Clipped
variable {M n u d r x y : ℕ} {H C : ℝ} {f : ℕ → ℕ} {L : List ℕ}

theorem narrow_charge_far (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (hf : Profile n f) (g : Estimates (index u) f)
    (large : 10^9 ≤ H) (size : H ≤ Saddle.T M) (p : Frame M H r)
    (U : T (Saddle.startBlock M)) (w : rad U ≤ radius M H/16)
    (eX : p.X = offsets (radius M H) U) (eI : p.I = inside (radius M H) U) :
    touched M p.X p.s p.a p.I *
      bandProduct (index u) (standard M) f p.X (liftShift p.s) (liftShift p.a) (rescale p.s p.A) ≤
      exp (-((p.m:ℝ)*Saddle.startBlock M*H^2)/10737418240 -
        (farSet M p.X p.I).card*(M:ℝ)/(274877906944*Saddle.startBlock M) + 1/(M:ℝ)) *
      bandProduct (index u) (standard M) f (Outlier.replace p.X p.I)
        (liftShift p.t) (liftShift p.b) (rescale p.t p.B) := by
  have mv := p.mv
  rw [eI] at mv
  have q := raw_narrow h S g (by linarith : 0 < H) size U w mv p.hr p.depthA p.depthB
  have b := narrow_weyl_far h S hf g large size U p.s p.a p.mv.actualRad p.mv.actualArg
  dsimp only at q b
  rw [m,eI,eX]
  apply (mul_le_mul_of_nonneg_left q (touched_nonneg _ _ _ _ _)).trans
  rw [← mul_assoc,exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (band_nonneg _ _ _ _ _ _ _)
  rw [exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact b.trans (Real.exp_le_exp.mpr (by
    linarith only [show 0 ≤ ((inside (radius M H) U)ᶜ.card:ℝ)*Saddle.startBlock M*H^2 by positivity]))

/-- A saving in the centred trace comparison is carried through exactly. -/
theorem charged_transfer_with_gain (p : Frame M H r) (gain : ℝ)
    (charge : touched M p.X p.s p.a p.I *
      bandProduct d (standard M) f p.X (liftShift p.s) (liftShift p.a) (rescale p.s p.A) ≤
      exp (-((p.m:ℝ)*Saddle.startBlock M*H^2)/10737418240 - gain + 1/(M:ℝ)) *
      bandProduct d (standard M) f (Outlier.replace p.X p.I)
        (liftShift p.t) (liftShift p.b) (rescale p.t p.B))
    (price : |bandDegree d (standard M) f - (Saddle.startBlock M:ℝ)*x| *
        |avg p.s - avg p.t| ≤ p.m*Saddle.startBlock M*H) :
    p.actual d f x ≤ exp (-((p.m:ℝ)*Saddle.startBlock M*H^2)/10737418240 +
      1/(M:ℝ) + p.m*Saddle.startBlock M*H - gain) * p.reference d f x := by
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  let D := bandDegree d (standard M) f - (Saddle.startBlock M:ℝ)*x
  have pr : D*(avg p.s-avg p.t) ≤ p.m*Saddle.startBlock M*H := by
    rw [← abs_mul] at price
    exact (le_abs_self _).trans price
  rw [actual,reference,weight_eq pn,weight_eq pn,mul_left_comm,← mul_assoc (exp (_ - _))]
  apply (mul_le_mul_of_nonneg_left charge (exp_pos _).le).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (band_nonneg _ _ _ _ _ _ _)
  rw [← exp_add,← exp_add,exp_le_exp]
  unfold D at pr
  linarith only [pr]

/-- High-band and touched Weyl comparison for a fitted narrow frame. -/
theorem fitted_narrow_far (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Sweep.Regular (index u) M f)
    (large : 10^9 ≤ H) (size : H ≤ Saddle.T M) (p : Frame M H r)
    (U : T (Saddle.startBlock M)) (w : rad U ≤ radius M H/16)
    (eX : p.X = offsets (radius M H) U) (eI : p.I = inside (radius M H) U) :
    p.actual (index u) f x ≤
      exp (-((p.m:ℝ)*Saddle.startBlock M*H^2)/10737418240 +
        1/(M:ℝ) + p.m*Saddle.startBlock M*H -
        (farSet M p.X p.I).card*(M:ℝ)/(274877906944*Saddle.startBlock M)) * p.reference (index u) f x :=
  charged_transfer_with_gain p _ (narrow_charge_far h S hf e.estimates large size p U w eX eI)
    (degree_payment h S g B hf e.estimates (by linarith) p.mv)

/-- After paying the deletion cost, the far-label saving is still available. -/
theorem paid_narrow_far (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Sweep.Regular (index u) M f)
    (large : 10^9 ≤ H) (size : H ≤ Saddle.T M)
    (cap : 10737418240*(C+H+2) ≤ H^2) (p : Frame M H r) (nonempty : 1 ≤ p.m)
    (U : T (Saddle.startBlock M)) (w : rad U ≤ radius M H/16)
    (eX : p.X = offsets (radius M H) U) (eI : p.I = inside (radius M H) U) :
    exp (C*Saddle.startBlock M*p.m) * p.actual (index u) f x ≤
      exp (-((Saddle.startBlock M:ℝ)*p.m) -
        (farSet M p.X p.I).card*(M:ℝ)/(274877906944*Saddle.startBlock M)) * p.reference (index u) f x := by
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  have big : 1 ≤ M := by have := big_M S;omega
  apply (mul_le_mul_of_nonneg_left (fitted_narrow_far h S g B hf e large size p U w eX eI) (exp_pos _).le).trans
  rw [← mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (ref_nn _ _ _ _)
  linarith only [absorb_error pn nonempty big (by norm_num) cap]

#print axioms narrow_charge_far
#print axioms charged_transfer_with_gain
#print axioms fitted_narrow_far
#print axioms paid_narrow_far

end OPAC038.Shift.Frame
