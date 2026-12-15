import StageLocal
import SliceMap

noncomputable section
open MeasureTheory MeasureTheory.Measure Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Stage.Volume
open Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
local instance circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
variable {d : ℕ}

def unroll (d : ℕ) : T (d+1) ≃ᵐ (UnitAddCircle × T d) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => UnitAddCircle) 0

theorem unroll_preserving (d : ℕ) : MeasurePreserving (unroll d) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => UnitAddCircle) 0

theorem unroll_apply (x : T (d+1)) :
    unroll d x = (x 0, fun i : Fin d => x i.succ) := by
  simp [unroll,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,Fin.zero_succAbove]
  rfl

def shear (d : ℕ) : (UnitAddCircle × T d) ≃ᵐ (UnitAddCircle × T d) where
  toFun z := (z.1,(fun _ => z.1) + z.2)
  invFun z := (z.1,z.2 - (fun _ => z.1))
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    change Measurable (fun z : UnitAddCircle × T d => (z.1, (fun _ : Fin d => z.1) + z.2))
    exact Continuous.measurable (by fun_prop)
  measurable_invFun := by
    change Measurable (fun z : UnitAddCircle × T d => (z.1, z.2 - (fun _ : Fin d => z.1)))
    exact Continuous.measurable (by fun_prop)

theorem shear_preserving (d : ℕ) : MeasurePreserving (shear d) := by
  rw [volume_eq_prod]
  refine (MeasurePreserving.id (volume : Measure UnitAddCircle)).skew_product
    (g:=fun t x => (fun _ : Fin d => t) + x) ?_ ?_
  · unfold Function.uncurry
    exact Continuous.measurable (by fun_prop)
  · exact ae_of_all _ fun _ => map_add_left_eq_self volume _

def rotate (d : ℕ) : (UnitAddCircle × T d) ≃ᵐ T (d+1) :=
  (shear d).trans (unroll d).symm

theorem rotate_preserving (d : ℕ) : MeasurePreserving (rotate d) :=
  (shear_preserving d).trans (MeasurePreserving.symm (unroll d) (unroll_preserving d))

theorem rotate_apply (z : UnitAddCircle × T d) :
    rotate d z = Fin.cons z.1 (fun a : Fin d => z.1 + z.2 a) := by
  apply (unroll d).injective
  change unroll d ((unroll d).symm (shear d z)) = _
  rw [MeasurableEquiv.apply_symm_apply, unroll_apply]
  simp [shear]
  rfl

abbrev R (d : ℕ) := Fin d → ℝ

def differences (d : ℕ) : R d →ₗ[ℝ] R d where
  toFun x a := x a + ∑ k, x k
  map_add' x y := by
    funext a
    simp only [Pi.add_apply,sum_add_distrib]
    ring
  map_smul' c x := by
    funext a
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sum]
    ring

theorem differences_apply (x : R d) (a : Fin d) :
    differences d x a = x a + ∑ k, x k := rfl

theorem differences_restore (x : R d) (a : Fin d) :
    differences d x a = restorePair (0,x) a.succ - restorePair (0,x) 0 := by
  simp [differences_apply]

theorem det_differences (d : ℕ) : LinearMap.det (differences d) = (d:ℝ)+1 := by
  rw [← LinearMap.det_toMatrix']
  have e : Complex.ofRealHom.mapMatrix (LinearMap.toMatrix' (differences d)) =
      Mollify.perturb (fun _ => 1) (fun _ => 1) univ := by
    ext i j
    change (((LinearMap.toMatrix' (differences d)) i j : ℝ) : ℂ) = _
    simp only [LinearMap.toMatrix'_apply,differences_apply,Mollify.perturb,
      Matrix.of_apply,mem_univ,if_true,Matrix.one_apply]
    by_cases h : i=j <;> simp [h]
  apply Complex.ofReal_injective
  change Complex.ofRealHom _ = _
  rw [RingHom.map_det,e,Mollify.det_perturb]
  simp [add_comm]

theorem differences_volume (s : Set (R d)) :
    volume (differences d '' s) = ENNReal.ofReal ((d:ℝ)+1) * volume s := by
  rw [Measure.addHaar_image_linearMap,det_differences,abs_of_pos (by positivity : 0 < (d:ℝ)+1)]


def cube (d : ℕ) : Set (R d) :=
  Set.univ.pi (fun _ : Fin d => Set.Ioc (-1/2:ℝ) (-1/2+1))

def domain (d : ℕ) : Set (R d) := differences d ⁻¹' cube d

theorem turns_preserving (d : ℕ) :
    MeasurePreserving (Clipped.turns (N:=d)) (volume.restrict (cube d)) volume := by
  unfold cube
  rw [show (volume : Measure (R d)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) from rfl,
    Measure.restrict_pi_pi]
  exact measurePreserving_pi _ (fun _ : Fin d => (volume : Measure UnitAddCircle))
    (fun _ => by
      have b := UnitAddCircle.measurePreserving_mk (-1/2)
      rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] at b
      exact b)

theorem differences_preserving (d : ℕ) :
    MeasurePreserving (differences d)
      (ENNReal.ofReal ((d:ℝ)+1) • volume.restrict (domain d)) (volume.restrict (cube d)) := by
  have hc : MeasurableSet (cube d) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have h := (differences d).continuous_of_finiteDimensional.measurable
  have hd : LinearMap.det (differences d) ≠ 0 := by rw [det_differences]; positivity
  have p : 0 < (d:ℝ)+1 := by positivity
  refine ⟨h,?_⟩
  unfold domain
  rw [Measure.map_smul,← Measure.restrict_map h hc,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd,
      det_differences,abs_of_pos (inv_pos.mpr p),Measure.restrict_smul,
      smul_smul,← ENNReal.ofReal_mul p.le,mul_inv_cancel₀ p.ne',ENNReal.ofReal_one,one_smul]

def centred (x : R d) (t : UnitAddCircle) : T (d+1) :=
  fun k => Clipped.turns (restorePair (0,x)) k + t

theorem rotate_centred (x : R d) (t : UnitAddCircle) :
    rotate d (t,Clipped.turns (differences d x)) =
    centred x (t - Clipped.turns (restorePair (0,x)) 0) := by
  rw [rotate_apply]
  funext k
  cases k using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, centred]
    abel
  | succ k =>
    simp only [Fin.cons_succ, centred, Clipped.turns, differences_restore, AddCircle.coe_sub]
    abel

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem integral_top {F : T (d+1) → G} (h : Integrable F) :
    (∫ x, F x) = ((d:ℝ)+1) • ∫ x in domain d, ∫ t : UnitAddCircle, F (centred x t) := by
  have hi : Integrable (F ∘ rotate d) (volume.prod volume) :=
    ((rotate_preserving d).integrable_comp_emb (rotate d).measurableEmbedding).mpr h
  let g := fun y : T d => ∫ t : UnitAddCircle, F (rotate d (t,y))
  have hg : Integrable g := hi.integral_prod_right
  have mp := (turns_preserving d).comp (differences_preserving d)
  have me : AEStronglyMeasurable g (Measure.map (Clipped.turns ∘ differences d)
        (ENNReal.ofReal ((d:ℝ)+1) • volume.restrict (domain d))) := by
    rw [mp.map_eq]
    exact hg.aestronglyMeasurable
  calc
    _ = ∫ z, (F ∘ rotate d) z := ((rotate_preserving d).integral_comp' F).symm
    _ = ∫ y, g y := integral_prod_symm _ hi
    _ = ∫ y, g y ∂Measure.map (Clipped.turns ∘ differences d)
        (ENNReal.ofReal ((d:ℝ)+1) • volume.restrict (domain d)) := by rw [mp.map_eq]
    _ = ∫ x, g (Clipped.turns (differences d x))
        ∂(ENNReal.ofReal ((d:ℝ)+1) • volume.restrict (domain d)) :=
      integral_map mp.measurable.aemeasurable me
    _ = _ := by
      rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      unfold g
      simp_rw [rotate_centred,sub_eq_add_neg]
      exact integral_add_right_eq_self (fun t => F (centred x t)) _

#print axioms rotate_preserving
#print axioms det_differences
#print axioms differences_preserving
#print axioms integral_top
end OPAC038.Torus.Iterated.Stage.Volume
