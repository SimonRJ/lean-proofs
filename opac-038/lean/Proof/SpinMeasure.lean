import SpinApprox

/-!
# Measurability of the actual contour density

The derivative at a point of nondifferentiability uses the totalised
Fréchet derivative. Its Borel measurability suffices here.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character Reflection EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r n : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}

open Mollify Deformation
variable {i j : ℕ}

theorem det_measurable (d : Fin r → T r → ℂ) :
    Measurable (derivDet d) := by
  have ent (i j : Fin r) :
      Measurable (fun z => matrix (fun i => d i ∘ turns) (pick z) i j) := by
    have ev : Continuous (fun A : E r →L[ℝ] ℂ => A (vec j)) := continuous_eval_const _
    exact measurable_const.add
      (ev.measurable.comp ((measurable_fderiv ℝ (d i ∘ turns)).comp pick_meas))
  unfold derivDet
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ (fun σ _ => measurable_const.mul
    (Finset.measurable_prod _ fun k _ => ent _ _))

theorem wave_measurable (D : Input i j) (hr : r = i+j) (u : ℕ) (k : ℤ) :
    let C := D.contour hr
    Measurable (fun z => wave (C.radius z) u k (C.angle z)) := by
  subst r
  dsimp only
  by_cases hu : u < i+j
  swap
  · simp only [wave,dif_neg hu]
    exact measurable_const
  let l := (⟨u,hu⟩ : Fin (i+j))
  change Measurable (fun z => wave _ l.val k _)
  generalize l = m
  cases m using Fin.addCases with
  | left a =>
    have eq (z : T i × T j) :
        wave ((D.contour (r:=i+j) rfl).radius z) (Fin.castAdd j a).val k
          ((D.contour (r:=i+j) rfl).angle z) =
        wave (Mollify.shifted D.top D.topBase z.1) a.val k z.1 := by
      rcases z with ⟨x,y⟩
      rw [D.radius_eq,D.angle_eq]
      have ha : (a:ℕ) < i+j := by omega
      simp only [wave,Fin.coe_castAdd,dif_pos ha,dif_pos a.isLt,Stage.joinRadii,if_pos a.isLt]
      change _ * fourier _ (Fin.append x _ (Fin.castAdd j a)) = _
      rw [Fin.append_left]
    simp only [eq]
    exact ((Mollify.chart D.topBase D.top_lip).cont a k).measurable.comp measurable_fst
  | right a =>
    have eq (z : T i × T j) :
        wave ((D.contour (r:=i+j) rfl).radius z) (Fin.natAdd i a).val k
          ((D.contour (r:=i+j) rfl).angle z) =
        wave (Mollify.shifted D.later D.laterBase z.2) a.val k z.2 * fourier k (D.centre z.1) := by
      rcases z with ⟨x,y⟩
      rw [D.radius_eq,D.angle_eq]
      have ha : i+(a:ℕ) < i+j := by omega
      simp only [wave,Fin.coe_natAdd,dif_pos ha,dif_pos a.isLt,Stage.joinRadii,
        if_neg (show ¬ i + (a : ℕ) < i by omega),Nat.add_sub_cancel_left]
      change _ * fourier _ (Fin.append x _ (Fin.natAdd i a)) = _
      rw [Fin.append_right,Pi.add_apply]
      simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul,mul_assoc]
    simp only [eq]
    exact (((Mollify.chart D.laterBase D.later_lip).cont a k).measurable.comp
      measurable_snd).mul ((fourier k).continuous.measurable.comp
      (D.centre_measurable.comp measurable_fst))

theorem density_measurable (D : Input i j) (hr : rank row = i+j)
    (ks : List ℕ) (n : ℕ) (f : ℕ → ℕ) :
    Measurable (Stage.density n f row ks (D.contour hr)) := by
  let C := D.contour hr
  have jac : Measurable C.jac := by
    have e : C.jac = fun z => derivDet D.top z.1 * derivDet D.later z.2 :=
      funext fun z => D.jac_eq hr z.1 z.2
    rw [e]
    exact ((det_measurable D.top).comp measurable_fst).mul
      ((det_measurable D.later).comp measurable_snd)
  have w (l k) : Measurable (fun z => wave (C.radius z) l k (C.angle z)) :=
    wave_measurable D hr l k
  have eng (L : List ℕ) (k : ℤ) :
      Measurable (fun z => engine (C.radius z) L k (C.angle z)) := by
    induction L with
    | nil => simp only [engine,List.map_nil,List.sum_nil]; exact measurable_const
    | cons l L ih => exact (w l k).add ih
  have ps (k : ℤ) : Measurable (fun z => S (C.radius z) k (C.angle z)) := eng _ _
  have high (m : ℕ) : Measurable (fun z => highProduct (C.radius z) f m (C.angle z)) := by
    induction m with
    | zero => simp only [highProduct]; exact measurable_const
    | succ m ih => exact ((ps ((m+2:ℕ):ℤ)).pow_const (f (m+2))).mul ih
  have dis (L : List Pair) :
      Measurable (fun z => discriminant (C.radius z) L (C.angle z)) := by
    induction L with
    | nil => simp only [discriminant,List.map_nil,List.prod_nil]; exact measurable_const
    | cons p L ih =>
      exact (measurable_const.sub ((w p.1 (-1)).mul (w p.2 1))).mul ih
  have mo : Measurable (fun z => mon (C.radius z) (target row) (C.angle z)) :=
    Finset.measurable_prod _ fun _ _ => w _ _
  exact (mo.mul ((dis (reverseAll 0 ks)).mul ((((ps 1).pow_const (f 1-1)).mul
    (high (n-1))).mul (dis (roots (rank row)))))).mul jac

#print axioms det_measurable
#print axioms wave_measurable
#print axioms density_measurable
end OPAC038.Torus.Iterated.Fitted.Spin
