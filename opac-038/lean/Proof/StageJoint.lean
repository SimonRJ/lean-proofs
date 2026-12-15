import StageCore

/-!
# Joint real substitution for the entire all-retained region
Widths and relative coordinates are measured in turns. The factor d+1
is the top trace determinant. The free rotation still has Haar mass one.
The formula applies to complex densities and their real norms.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Stage.Volume
open Compact.Slice Clipped ClippedProduct
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {d j : ℕ}

def topDomain (a : Input (d+1) j) : Set (R d) :=
  {x | rad (turns (restorePair (0,x))) < a.b/16 ∧
       (∀ k, |restorePair (0,x) k| < a.b)}

def laterDomain (w : Fin j → ℝ) : Set (R j) :=
  {Y | ∀ k, |Y k| < w k}

theorem later_measurable (w : Fin j → ℝ) : MeasurableSet (laterDomain w) := by
  unfold laterDomain
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun k => (isOpen_lt (continuous_apply k).abs
    continuous_const).measurableSet

theorem later_subset {w : Fin j → ℝ} (hw : ∀ k, w k ≤ 1/2) :
    laterDomain w ⊆ cube j := by
  intro y hy k _
  have v := abs_lt.mp ((hy k).trans_le (hw k))
  change -1/2 < y k ∧ y k ≤ -1/2 + 1
  constructor <;> linarith only [v.1,v.2]

theorem later_dist {y : R j} (hy : y ∈ cube j) (k : Fin j) :
    dist (turns y k) 0 = |y k| := by
  rw [dist_zero_right]
  apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
  rw [abs_one,abs_le]
  have m : -1/2 < y k ∧ y k ≤ -1/2 + 1 := hy k (Set.mem_univ _)
  constructor <;> linarith only [m.1,m.2]

variable (a : Input (d+1) j) (w : Fin j → ℝ)

theorem top_measurable : MeasurableSet (topDomain a) := by
  have e : topDomain a = slice a (fun _ => 1) 0 := by
    ext x
    simp [topDomain,slice]
  rw [e]
  exact slice_measurable _ _ _

theorem slice_inside {y : R j} (hy : y ∈ cube j) (h : y ∈ laterDomain w) :
    slice a w (turns y) = topDomain a := by
  ext x
  constructor
  · intro v; exact ⟨v.1,v.2.1⟩
  · intro v
    refine ⟨v.1,v.2,?_⟩
    intro k
    rw [later_dist hy]
    exact h k

theorem slice_outside {y : R j} (hy : y ∈ cube j) (h : y ∉ laterDomain w) :
    slice a w (turns y) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false,iff_false]
  intro hx
  apply h
  intro k
  rw [← later_dist hy k]
  exact hx.2.2 k

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem joint_integral (hw : ∀ k, w k ≤ 1/2)
    {F : T (d+1) × T j → G} (h : Integrable F) :
    (∫ z in a.core w, F z) =
      ((d:ℝ)+1) • ∫ Y in laterDomain w, ∫ x in topDomain a, ∫ t : UnitAddCircle,
        F (centred x t,turns Y) := by
  let H := (a.core w).indicator F
  let g := fun y => ∫ u, H (u,y)
  let f := fun Y : R j => ∫ x in topDomain a, ∫ t : UnitAddCircle, F (centred x t,turns Y)
  have ht : Integrable F (volume.prod volume) := h
  have hi : Integrable H (volume.prod volume) := ht.indicator (a.core_measurable w)
  have hg : Integrable g := hi.integral_prod_right
  have cut (y : T j) :
      g y = ∫ u in {u | (u,y) ∈ a.core w}, F (u,y) := by
    have m : MeasurableSet {u | (u,y) ∈ a.core w} :=
      (measurable_id.prodMk measurable_const) (a.core_measurable w)
    rw [← integral_indicator m]
    apply integral_congr_ae
    filter_upwards with u
    by_cases hu : (u,y) ∈ a.core w <;> simp [H, Set.indicator,hu]
  have mp := turns_preserving j
  have me : AEStronglyMeasurable g
      (Measure.map (turns (N:=j)) (volume.restrict (cube j))) := by
    rw [mp.map_eq]
    exact hg.aestronglyMeasurable
  calc
    _ = ∫ z, H z := (integral_indicator (a.core_measurable w)).symm
    _ = ∫ y, g y := integral_prod_symm _ hi
    _ = ∫ y, g y ∂Measure.map (turns (N:=j)) (volume.restrict (cube j)) := by rw [mp.map_eq]
    _ = ∫ Y in cube j, g (turns Y) := integral_map mp.measurable.aemeasurable me
    _ = ∫ Y in cube j, ((d:ℝ)+1) • (laterDomain w).indicator f Y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc) :
        MeasurableSet (cube j)), mp.quasiMeasurePreserving.ae ht.prod_left_ae] with Y hy hY
      have hfy : Integrable (fun u => F (u, turns Y)) := hY
      rw [cut,core_integral a w _ hfy]
      by_cases k : Y ∈ laterDomain w
      · rw [slice_inside a w hy k,Set.indicator_of_mem k]
      · rw [slice_outside a w hy k,Set.indicator_of_not_mem k]
        simp
    _ = _ := by
      rw [integral_smul, integral_indicator (later_measurable w),
        Measure.restrict_restrict (later_measurable w),
        Set.inter_eq_self_of_subset_left (later_subset hw)]

/-- When the pulled-back integrand is rotation independent on the core
    the Haar coordinate integrates to one. This suffices for complex
    weights as well as their absolute values. -/
theorem joint_invariant [CompleteSpace G] (hw : ∀ k, w k ≤ 1/2)
    {F : T (d+1) × T j → G} (h : Integrable F)
    (inv : ∀ Y ∈ laterDomain w, ∀ x ∈ topDomain a, ∀ t : UnitAddCircle,
      F (centred x t,turns Y) = F (centred x 0,turns Y)) :
    (∫ z in a.core w, F z) =
      ((d:ℝ)+1) • ∫ Y in laterDomain w, ∫ x in topDomain a,
        F (centred x 0,turns Y) := by
  rw [joint_integral a w hw h]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (later_measurable w)] with Y hY
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (top_measurable a)] with x hx
  have eq : (fun t : UnitAddCircle => F (centred x t,turns Y)) =
      fun _ => F (centred x 0,turns Y) := funext (inv Y hY x hx)
  rw [eq, integral_const]
  simp

#print axioms joint_invariant
#print axioms top_measurable
#print axioms later_measurable
#print axioms joint_integral

end OPAC038.Torus.Iterated.Stage.Volume
