import QuantRateExteriorParts
import QuantRateNodes
import QuantBandSaving

/-! Row bounds with a differentiability assumption only on the
retained coordinates. The first-block determinant is handled
separately because the centre changes all of its rows. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.JacEstimate
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Clipped Mollify Deformation
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {i j : ℕ}

def row (d : Input i j) (Y : T j) (k : Fin j) : ℝ :=
  ∑ l, ‖matrix (fun k => d.later k ∘ turns) (pick Y) k l‖

theorem row_small (d : Input i j) (Y : T j) (k : Fin j)
    (h : LipschitzWith 1 (d.laterFn k)) : row d Y k ≤ 3 := by
  have L : LipschitzWith 1 (d.later k) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact ((h.dist_le_mul (x k) (y k))).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y k) (by norm_num))
  have b : ‖fderiv ℝ (d.later k ∘ turns) (pick Y)‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=pick Y) (L.comp turns_lip)
  unfold row
  apply (sum_le_sum (fun l _ => norm_add_le ((1:Mat j) k l)
    (fderiv ℝ (d.later k ∘ turns) (pick Y) (vec l)))).trans
  rw [sum_add_distrib,show (3:ℝ) = 1+2 by norm_num]
  apply add_le_add _ ((row_norm _).trans (by linarith only [b]))
  simp [Matrix.one_apply,apply_ite norm]

theorem row_inner (d : Input i j) (Y : T j) (k : Fin j) {b : ℂ}
    (df : HasDerivAt (fun t : ℝ => d.laterFn k (t:UnitAddCircle)) b (rel (Y k))) :
    row d Y k = ‖1+b‖ := by
  let X := fun t => rel (Y t)
  have xy : turns X = Y := funext fun t => cast_rel _
  have m (l : Fin j) : matrix (fun k => d.later k ∘ turns) (pick Y) k l =
      if k=l then 1+b else 0 := by
    let A : Mollify.E j →L[ℝ] ℝ := ContinuousLinearMap.proj k
    have g : HasDerivAt (fun t : ℝ => d.laterFn k (t:UnitAddCircle)) b (A X) := df
    have dg : HasFDerivAt (d.later k ∘ turns)
        (((1 : ℝ →L[ℝ] ℝ).smulRight b).comp A) X :=
      g.hasFDerivAt.comp X A.hasFDerivAt
    have q : Desc (d.later k ∘ turns) := fun _ _ h => congrArg (d.later k) h
    rw [matrix,Matrix.of_apply,q.der _ X ((picked _).trans xy.symm),dg.fderiv,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply,Complex.real_smul]
    simp only [A,ContinuousLinearMap.proj_apply,Matrix.one_apply]
    by_cases h : k=l <;> simp [vec,h]
  simp [row,m,apply_ite norm]

theorem top_inner (d : Input i j) (X : T i) (hx : X ∈ d.narrow)
    (hy : ∀ k, dist (X k) (d.centre X) < d.b)
    (a : Fin i → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1/2)
    (df : ∀ k, HasDerivAt (fun t : ℝ => d.topFn k (t:UnitAddCircle)) (a k) (d.relative X k)) :
    ‖derivDet d.top X‖ ≤ exp 1 * ∏ k, ‖1+a k‖ := by
  have core : (X,0) ∈ d.core (fun _ => 1) := ⟨hx,hy,fun _ => by simp⟩
  obtain ⟨h,e⟩ := d.core_repr core
  let W : Mollify.E i := fun k => d.relative X k + rel (d.centre X)
  have hm : mean (le_refl i) W = rel (d.centre X) := by
    have hpos : (i:ℝ) ≠ 0 := by exact_mod_cast d.hi.ne'
    rw [mean_apply]
    change (i:ℝ)⁻¹ * (∑ k, (d.relative X k + rel (d.centre X))) = _
    rw [sum_add_distrib,h.1,sum_const,zero_add,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hpos,one_mul]
  have off : Mollify.offset (le_refl i) W = d.relative X := by
    funext k
    rw [Mollify.offset,hm]
    exact add_sub_cancel_right (d.relative X k) _
  have interior : Interior (le_refl i) d.b W := by
    rw [Interior,off]
    exact ⟨h.2.1,h.2.2.1⟩
  have hdf : ∀ k, HasDerivAt (fun t : ℝ => d.topFn k (t:UnitAddCircle))
        (a k) (W k - mean (le_refl i) W) := by
    intro k
    rw [hm, show W k - rel (d.centre X) = d.relative X k from add_sub_cancel_right _ _]
    exact df k
  have nz (k) : 1+a k ≠ 0 := norm_pos_iff.mp
    (by linarith only [Mollify.away_zero (ha k)])
  have det : derivDet d.top (turns W) = (∏ k, (1+a k)) * correction (le_refl i) a :=
    Mollify.local_jacobian (le_refl i) d.hi d.small interior hdf nz
  have ew : turns W = X := by
    funext k
    change ((d.relative X k + rel (d.centre X) : ℝ):UnitAddCircle) = X k
    rw [AddCircle.coe_add,Input.relative,cast_rel,cast_rel,sub_add_cancel]
  rw [ew] at det
  rw [det,norm_mul,norm_prod,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun _ _ => norm_nonneg _))
  have b := correction_close (le_refl i) d.hi le_rfl ha
  have t := norm_sub_norm_le (correction (le_refl i) a) 1
  rw [norm_one] at t
  linarith only [b,t,Real.add_one_le_exp 1]

#print axioms row_small
#print axioms row_inner
#print axioms top_inner
end OPAC038.Torus.Iterated.Fitted.Outside.JacEstimate
