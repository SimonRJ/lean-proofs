import OutsidePivot

/-!
# Integrating the partially retained top block on its own torus

The deleted labels may be scattered. The recovered trace depends on
the deleted angles, while all retained differences are integrated with
their exact scale. A single full rotation costs no extra volume.
-/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.Volume Stage.ClippedProduct Compact.Slice Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {k j d m : ℕ} {t R u : ℝ}

variable (D : Input k j) (e : Fin k ≃ Fin (d+1) ⊕ Fin m)

def topArea : Set (T k) :=
  {x | x ∈ D.narrow ∧ ∀ i, dist (x (e.symm (.inl i))) (D.centre x) ≤ D.b}

def topVector (t : ℝ) (x : T k) : Vector (d+1) :=
  fun i => rel (x (e.symm (.inl i)) - D.centre x) / t

def topAngular (t R u : ℝ) : T k → ℝ :=
  (topArea D e).indicator (fun x =>
    exp ((∑ i, topVector D e t x i)^2/2) * ordinary k (d+1) m R u (topVector D e t x))

theorem topArea_measurable : MeasurableSet (topArea D e) := by
  simp only [topArea,Set.setOf_and,Set.setOf_forall]
  exact D.narrow_open.measurableSet.inter (MeasurableSet.iInter fun i =>
    measurableSet_le ((measurable_pi_apply _).dist D.centre_measurable) measurable_const)

theorem topAngular_nn (t R u : ℝ) (x : T k) : 0 ≤ topAngular D e t R u x :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg (exp_pos _).le (ordinary_nn _ _ _ _ _ _)) x

theorem topAngular_measurable (t : ℝ) (hR : 1 ≤ R) (u : ℝ) :
    Measurable (topAngular D e t R u) := by
  let V : T k → Vector (d+1) := fun x i =>
    (AddCircle.measurableEquivIoc 1 (-1/2) (x (e.symm (.inl i)) - D.centre x)).1 / t
  have mv : Measurable V := measurable_pi_lambda _ fun i =>
    (measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc 1 (-1/2)).measurable.comp
      ((show Measurable (fun x : T k => x (e.symm (.inl i))) from measurable_pi_apply _).sub D.centre_measurable))).div_const _
  have eq : topAngular D e t R u = (topArea D e).indicator (fun x =>
      exp ((∑ i, V x i)^2/2) * ordinary k (d+1) m R u (V x)) := by
    funext x
    by_cases hx : x ∈ topArea D e
    · have id : topVector D e t x = V x := by
        funext i
        let z := x (e.symm (.inl i)) - D.centre x
        have hz : |rel z| ≤ D.b := by
          rw [abs_rel,← dist_eq_norm]
          exact hx.2 i
        have lim : rel z ∈ Set.Ioc (-1/2:ℝ) (-1/2+1) := by
          constructor <;> linarith only [(abs_le.mp hz).1,(abs_le.mp hz).2,D.small.small]
        let p := AddCircle.measurableEquivIoc 1 (-1/2)
        have h : rel z = (AddCircle.measurableEquivIoc 1 (-1/2) z).1 :=
          Stage.Volume.coe_injective lim (p z).2 ((cast_rel z).trans (p.symm_apply_apply z).symm)
        exact congrArg (· / t) h
      rw [topAngular,Set.indicator_of_mem hx,Set.indicator_of_mem hx,id]
    · rw [topAngular,Set.indicator_of_not_mem hx,Set.indicator_of_not_mem hx]
  have c : Continuous (ordinary k (d+1) m R u) :=
    (Compact.Slice.weight_cont k).mul
      (continuous_const.mul ((padded_cont D.hi hR d m).pow 2)).rexp
  rw [eq]
  exact (((((Finset.measurable_sum univ fun i _ =>
    (measurable_pi_apply i).comp mv).pow_const 2).div_const 2).exp).mul
      (c.measurable.comp mv)).indicator (topArea_measurable D e)


/-- The top strip is a fundamental domain. The estimate on that strip
can use a nonnegative majorant integrable on the entire real slice. -/
theorem from_top_strip (ht : 0 < t) {H : T k → ℝ}
    (hm : Measurable H) (hn : ∀ x, 0 ≤ H x)
    {V : T m × Vector d → ℝ} (vn : ∀ z, 0 ≤ V z) (vi : Integrable V)
    (bound : ∀ z ∈ topStrip d m t, H (injectTop e t z) ≤ V z.2) :
    Integrable H ∧ (∫ x, H x) ≤ topScale t d * ∫ y, V y := by
  have mp := top_push e ht
  have ms : MeasurableSet (topStrip d m t) :=
    MeasurableSet.univ.prod (MeasurableSet.univ.prod
      ((stretch_emb (fun _ : Fin d => ht)).measurable (domain_measurable d)))
  have iw : Integrable (fun z : Raw d m => V z.2) := by
    simpa only [one_mul] using
      (integrable_const (μ:=(volume : Measure UnitAddCircle)) (1:ℝ)).mul_prod vi
  have aim : ∀ᵐ z ∂volume.restrict (topStrip d m t), H (injectTop e t z) ≤ V z.2 :=
    (ae_restrict_mem ms).mono bound
  have ig : Integrable (H ∘ injectTop e t) (volume.restrict (topStrip d m t)) := by
    apply iw.restrict.mono' (hm.comp mp.measurable).aestronglyMeasurable
    filter_upwards [aim] with z hz
    simpa only [Function.comp_apply,Real.norm_of_nonneg (hn _)] using hz
  refine ⟨(mp.integrable_comp hm.aestronglyMeasurable).mp
    (ig.smul_measure ENNReal.ofReal_ne_top),?_⟩
  have pos : 0 ≤ topScale t d := by unfold topScale; positivity
  calc
    _ = ∫ x, H x ∂Measure.map (injectTop e t)
        (ENNReal.ofReal (topScale t d) • volume.restrict (topStrip d m t)) := by rw [mp.map_eq]
    _ = topScale t d * ∫ z in topStrip d m t, H (injectTop e t z) := by
      rw [integral_map mp.measurable.aemeasurable hm.aestronglyMeasurable,integral_smul_measure,
        ENNReal.toReal_ofReal pos,smul_eq_mul]
    _ ≤ topScale t d * ∫ z : Raw d m, V z.2 := by
      apply mul_le_mul_of_nonneg_left _ pos
      exact (integral_mono_ae ig iw.restrict aim).trans
        (integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun z => vn z.2)) iw)
    _ = _ := by
      rw [Measure.volume_eq_prod,integral_fun_snd,measureReal_univ_eq_one,one_smul]

theorem topAngular_pull (ht : 0 < t) (db : D.b = t*R) (few : m < d+1)
    (cut : Cut (t*R)) (z : Raw d m) (dom : z ∈ topStrip d m t) :
    topAngular D e t R u (injectTop e t z) ≤
      slice k d m R u (((d+1:ℕ):ℝ) * offset cut few z.2.1 / t) z.2.2 := by
  rw [← clipped_trace_eq]
  by_cases hx : injectTop e t z ∈ topArea D e
  · have a : Active (t*R) (injectTop e t z) := db ▸ D.narrow_active hx.1
    have c : D.centre (injectTop e t z) = pivot (t*R) (injectTop e t z) := by
      rw [D.centre_narrow hx.1,db]
    have id (i : Fin (d+1)) : injectTop e t z (e.symm (Sum.inl i)) =
        retained t (z.1,z.2.2) i := by
      exact MeasurableEquiv.piCongrLeft_apply_apply e.symm (β:=fun _ : Fin k => UnitAddCircle)
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (d+1) ⊕ Fin m => UnitAddCircle)).symm
          (retained t (z.1,z.2.2), (fun _ => spin t (z.1,z.2.2)) + z.2.1)) (Sum.inl i)
    have sm (i : Fin (d+1)) : dist (retained t (z.1,z.2.2) i)
        (pivot (t*R) (injectTop e t z)) ≤ t*R := by
      rw [← id,← c,← db]
      exact hx.2 i
    obtain ⟨_,v,l⟩ := active_lifts e ht cut few z dom a sm
    have hV : topVector D e t (injectTop e t z) =
        restorePair (deletedTrace (clipAngle t cut few) z.2.1,z.2.2) := by
      funext i
      rw [topVector,id,c,v,mul_div_cancel_left₀ _ ht.ne']
    rw [topAngular,Set.indicator_of_mem hx,hV,sum_restorePair,slice,Set.indicator_of_mem l]
  · rw [topAngular,Set.indicator_of_not_mem hx]
    exact slice_nn _ _ _ _ _ _ _

/-- All displacements of the slice trace and all deleted angles are
integrated. The retained count contributes the factor (d+1) t^d. -/
theorem topAngular_bound (ht : 0 < t) (db : D.b = t*R) (key : k = top a)
    (eq : d+1+m = k) (pos : 1 ≤ m) (near : 9*k ≤ 10*(d+1)) (big : 10^6 ≤ R)
    (lo : 0 ≤ u) (hi : u ≤ 1/2304) :
    Integrable (topAngular D e t R u) ∧ (∫ x, topAngular D e t R u x) ≤
      topScale t d * (exp (4*((k:ℝ)*m)) * sliceMass k R) := by
  subst k
  have few : m < d+1 := by omega
  have cut : Cut (t*R) := db ▸ D.small
  have ctl := balanced_slice (a:=a) ht cut few eq pos near big lo hi
  obtain ⟨ok,b⟩ := from_top_strip e ht (topAngular_measurable D e t (by linarith : 1 ≤ R) u)
    (topAngular_nn D e t R u) ctl.nn ctl.finite (topAngular_pull D e ht db few cut)
  exact ⟨ok,b.trans (mul_le_mul_of_nonneg_left ctl.estimate (by unfold topScale; positivity))⟩

#print axioms topAngular_measurable
#print axioms from_top_strip
#print axioms topAngular_pull
#print axioms topAngular_bound
end OPAC038.Torus.Iterated.Fitted.Outside

