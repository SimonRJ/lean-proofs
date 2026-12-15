import OutsidePush

/-!
# The retained angular density of a later block
The inverse uses the half-open interval as a Borel representative and
agrees with the shortest lift on the retained sector.
-/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.Volume Clipped Compact
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {k p m : ℕ} {s L t : ℝ}
variable (e : Fin k ≃ Fin p ⊕ Fin m)

def principalTurn (z : UnitAddCircle) : ℝ :=
  (AddCircle.measurableEquivIoc 1 (-1/2) z).1

theorem principalTurn_measurable : Measurable principalTurn :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 (-1/2)).measurable

theorem principalTurn_coe {y : ℝ} (hy : |y| < 1/2) :
    principalTurn (y : UnitAddCircle) = y := by
  have hy' : y ∈ Set.Ioc (-1/2:ℝ) (-1/2+1) := by
    constructor <;> linarith only [(abs_lt.mp hy).1,(abs_lt.mp hy).2]
  exact congrArg Subtype.val ((AddCircle.measurableEquivIoc 1 (-1/2)).apply_symm_apply ⟨y,hy'⟩)

theorem principalTurn_rel {z : UnitAddCircle} (hz : dist z 0 < 1/2) :
    principalTurn z = rel z := by
  have h : |rel z| < 1/2 := by rw [abs_rel,← dist_zero_right]; exact hz
  simpa only [cast_rel] using principalTurn_coe h

theorem retained_label (x : T k) (i : Fin p) :
    ((join e).symm x).1 i = x (e.symm (.inl i)) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (join e).surjective x
  rw [MeasurableEquiv.symm_apply_apply]
  exact (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β:=fun _ : Fin k => UnitAddCircle)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin m => UnitAddCircle)).symm
        (u,v)) (Sum.inl i)).symm

theorem mem_suffixRegion (x : T k) (w : R p) :
    x ∈ suffixRegion e w ↔ ∀ i, dist (x (e.symm (.inl i))) 0 < w i := by
  simp only [suffixRegion,Set.mem_preimage,Set.mem_prod,Set.mem_univ,and_true,
    sector,Set.mem_setOf_eq,retained_label]

def retainedVector (s : ℝ) (x : T k) : R p :=
  fun i => principalTurn (((join e).symm x).1 i) / s

theorem retainedVector_measurable (s : ℝ) : Measurable (retainedVector e s) :=
  measurable_pi_lambda _ fun i => (principalTurn_measurable.comp
    ((measurable_pi_apply i).comp (measurable_fst.comp (join e).symm.measurable))).div_const _

theorem retainedVector_inject (hs : 0 < s) (hw : s * L ≤ 1/2000)
    {z : T m × R p} (hz : z.2 ∈ Slice.cube p L) :
    retainedVector e s (injectSuffix e (fun _ => s) z) = z.2 := by
  funext i
  simp only [retainedVector,injectSuffix,MeasurableEquiv.symm_apply_apply]
  change principalTurn ((s * z.2 i:ℝ) : UnitAddCircle) / s = _
  have u : |s * z.2 i| < 1/2 := by
    rw [abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (Slice.cube_iff.mp hz i) hs.le).trans_lt
      (by linarith only [hw])
  rw [principalTurn_coe u,mul_div_cancel_left₀ _ hs.ne']

def onSector (s L : ℝ) (F : R p → ℝ) : T k → ℝ :=
  (suffixRegion e (fun _ => s * L)).indicator (F ∘ retainedVector e s)

theorem onSector_of_mem (hw : s * L ≤ 1/2000) {F : R p → ℝ} {x : T k}
    (hx : ∀ i, dist (x (e.symm (.inl i))) 0 < s * L) :
    onSector e s L F x = F (fun i => rel (x (e.symm (.inl i))) / s) := by
  rw [onSector,Set.indicator_of_mem ((mem_suffixRegion e x (fun _ => s * L)).mpr hx),
    Function.comp_apply]
  apply congrArg F
  funext i
  rw [retainedVector,retained_label,principalTurn_rel
    ((hx i).trans_le (by linarith only [hw]))]

theorem onSector_nonneg (s L : ℝ) {F : R p → ℝ} (hn : ∀ x, 0 ≤ F x) (x : T k) :
    0 ≤ onSector e s L F x :=
  Set.indicator_nonneg (fun _ _ => hn _) _

/-- Pushing forward the retained box gives an equality. The order of
retained labels is arbitrary, and all deleted labels integrate out. -/
theorem sector_integral (hs : 0 < s) (hw : s * L ≤ 1/2000)
    {F : R p → ℝ} (hm : Measurable F) (hi : IntegrableOn F (Slice.cube p L)) :
    Measurable (onSector e s L F) ∧ Integrable (onSector e s L F) ∧
      (∫ x, onSector e s L F x) = s^p * ∫ y in Slice.cube p L, F y := by
  let v : Measure (T m) := volume
  let u : Measure (R p) := volume.restrict (Slice.cube p L)
  let f := injectSuffix e (fun _ => s)
  let G := F ∘ retainedVector e s
  let B := suffixRegion e (fun _ => s * L)
  have ms : MeasurableSet B := (join e).symm.measurable
    ((sector_measurable _).prod MeasurableSet.univ)
  have mg : Measurable G := hm.comp (retainedVector_measurable e _)
  have mp : MeasurePreserving f (ENNReal.ofReal (s^p) • (v.prod u)) (volume.restrict B) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      suffix_push e (fun _ => s) (fun _ => hs) L (fun _ => by linarith only [hw])
  have eq : G ∘ f =ᵐ[v.prod u] (fun z => F z.2) := by
    have h : ∀ᵐ z ∂v.prod u, z.2 ∈ Slice.cube p L :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (Slice.cube_compact p L).measurableSet)
    filter_upwards [h] with z hz
    exact congrArg F (retainedVector_inject e hs hw hz)
  have int : Integrable (fun z => F z.2) (v.prod u) := by
    have hy : Integrable F u := hi
    simpa only [one_mul] using ((integrable_const (μ:=v) (1:ℝ)).mul_prod hy)
  change Measurable (B.indicator G) ∧ Integrable (B.indicator G) ∧
    (∫ x, B.indicator G x) = _
  refine ⟨mg.indicator ms,(integrable_indicator_iff ms).mpr ?_,?_⟩
  · exact (mp.integrable_comp mg.aestronglyMeasurable).mp
      ((int.congr eq.symm).smul_measure ENNReal.ofReal_ne_top)
  · rw [integral_indicator ms,← mp.map_eq,
      integral_map mp.measurable.aemeasurable mg.aestronglyMeasurable,
      integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
      integral_congr_ae (show (fun x => G (f x)) =ᵐ[v.prod u] (fun z => F z.2) from eq),
      integral_prod _ int]
    simp [v,u]

def laterWeight (s L t : ℝ) : T k → ℝ := onSector e s L (ordinary k p m L t)

theorem laterWeight_of_mem (hw : s * L ≤ 1/2000) {x : T k}
    (hx : ∀ i, dist (x (e.symm (.inl i))) 0 < s * L) :
    laterWeight e s L t x =
      ordinary k p m L t (fun i => rel (x (e.symm (.inl i))) / s) :=
  onSector_of_mem e hw hx

theorem laterWeight_of_not_mem {x : T k}
    (hx : ¬ ∀ i, dist (x (e.symm (.inl i))) 0 < s * L) :
    laterWeight e s L t x = 0 := by
  rw [laterWeight,onSector,Set.indicator_of_not_mem]
  exact mt (mem_suffixRegion e x (fun _ => s * L)).mp hx

theorem laterWeight_nonneg (s L t : ℝ) (x : T k) :
    0 ≤ laterWeight e s L t x :=
  onSector_nonneg e s L (ordinary_nn k p m L t) x

theorem ordinary_cont (hk : 1 ≤ k) (hr : 1 ≤ L) (p m : ℕ) (t : ℝ) :
    Continuous (ordinary k p m L t) := by
  cases p with
  | zero => exact continuous_of_discreteTopology
  | succ d =>
    exact (Slice.weight_cont k).mul
      (continuous_const.mul ((Slice.padded_cont hk hr d m).pow 2)).rexp

/-- This estimate includes the case p = 0, when no angle is retained. -/
theorem laterWeight_bound (hk : k ∈ a.fittedPlan.ks) (eq : p+m = k)
    (pos : 1 ≤ m) (big : 10^6 ≤ L) (lo : 0 ≤ t) (hi : t ≤ 1/2304)
    (hs : 0 < s) (hw : s * L ≤ 1/2000) :
    Measurable (laterWeight e s L t) ∧ Integrable (laterWeight e s L t) ∧
    (∫ x, laterWeight e s L t x) ≤ s^p * (exp (4*((k:ℝ)*m)) * boxMass k L) := by
  have h := box_control hk eq pos big lo hi
  have ho := ordinary_cont (show 1 ≤ k by omega) (show 1 ≤ L by linarith) p m t
  obtain ⟨me,i,v⟩ := sector_integral e hs hw ho.measurable h.finite
  exact ⟨me,i,v.trans_le (mul_le_mul_of_nonneg_left h.estimate (pow_nonneg hs.le _))⟩

#print axioms sector_integral
#print axioms laterWeight_of_mem
#print axioms laterWeight_bound
end OPAC038.Torus.Iterated.Fitted.Outside
