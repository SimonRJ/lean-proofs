import OutsidePivot
import FittedEstimates

/-!
# All-retained angular weights
For unchanged blocks the unnormalised exponential envelope can be
integrated on the actual circle coordinates. The cap and trace slice
in these identities are exactly those defining the central mass.
-/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.Volume Stage.ClippedProduct Clipped Compact.Slice PhaseSum
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {L s t : ℝ} {S : Set (Coord a (first a))}

theorem fixed_rel_measurable : Measurable Clipped.rel := by
  let e := AddCircle.measurableEquivIco 1 (-1/2)
  have eq : Clipped.rel = fun x => (e x).val := by
    funext x
    have b : Clipped.rel x ∈ Set.Ico (-1/2:ℝ) (-1/2+1) := by
      let z := Classical.choose (Clipped.lifts x)
      change -1/2 ≤ z - round z ∧ z - round z < -1/2 + 1
      constructor <;> linarith only [round_le_add_half z,sub_half_lt_round z]
    have h : (⟨Clipped.rel x,b⟩ : Set.Ico (-1/2:ℝ) (-1/2+1)) = e x := by
      apply e.symm.injective
      rw [MeasurableEquiv.symm_apply_apply]
      exact Clipped.cast_rel x
    exact congrArg Subtype.val h
  rw [eq]
  exact measurable_subtype_coe.comp e.measurable

theorem fixed_rel_small {x : ℝ} (hx : |x| ≤ 1/2000) :
    rel (x:UnitAddCircle) = x := by
  have h : |rel (x:UnitAddCircle)| = |x| := by
    rw [abs_rel]
    exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [abs_one]; linarith)
  have sm {y : ℝ} (hy : |y| ≤ 1/2000) : y ∈ Set.Ioc (-1/2:ℝ) (-1/2+1) := by
    constructor <;> linarith only [(abs_le.mp hy).1,(abs_le.mp hy).2]
  exact coe_injective (sm (h.trans_le hx)) (sm hx) (cast_rel _)

theorem unchanged_measurable (big : 10^6 ≤ L)
    (inner : sectionBox (dim a (first a)) (L/32) ⊆ S)
    (outer : S ⊆ sectionBox (dim a (first a)) L) (i : Fin (blocks a)) :
    Measurable (unchanged a L i) := by
  have h := coordinate_reference _ _ _ _ big inner outer (dim_pos a) i
  exact (block_properties a S L big inner outer i).1.mul (continuous_exp.measurable.comp h.measurable)


/-- Transport an integrable nonnegative model from a real source to a
restricted angular domain, using only almost-everywhere inversion. -/
private theorem fixed_map {X Y : Type} [MeasurableSpace X] [MeasureSpace Y]
    {μ : Measure X} {E : Set Y} {φ : X → Y} {f : X → ℝ} {g : Y → ℝ} {c : ℝ}
    (hc : 0 < c) (hE : MeasurableSet E)
    (hp : MeasurePreserving φ (ENNReal.ofReal c • μ) (volume.restrict E))
    (hm : Measurable g) (hi : Integrable f μ)
    (he : ∀ᵐ x ∂μ, g (φ x) = f x) :
    Integrable (E.indicator g) ∧ (∫ y, E.indicator g y) = c * ∫ x, f x ∂μ := by
  have hh : (fun x => g (φ x)) =ᵐ[ENNReal.ofReal c • μ] f :=
    (Measure.ae_smul_measure_iff (ENNReal.ofReal_pos.mpr hc).ne').mpr he
  have hgm : AEStronglyMeasurable g (Measure.map φ (ENNReal.ofReal c • μ)) :=
    hm.aestronglyMeasurable
  constructor
  · apply (integrable_indicator_iff hE).mpr
    rw [IntegrableOn, ← hp.map_eq]
    apply (integrable_map_measure hgm hp.measurable.aemeasurable).mpr
    exact (hi.smul_measure ENNReal.ofReal_ne_top).congr hh.symm
  · rw [integral_indicator hE, ← hp.map_eq, integral_map hp.measurable.aemeasurable hgm,
        integral_congr_ae hh, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]

def fixedLater (a : Sample) (L : ℝ) (i : Fin (blocks a)) (s : ℝ) : T (dim a i) → ℝ :=
  (sector (fun _ => s * L)).indicator
    (fun x => unchanged a L i (fun j => Clipped.rel (x j) / s))

theorem fixedLater_bound (big : 10^6 ≤ L)
    (inner : sectionBox (dim a (first a)) (L/32) ⊆ S)
    (outer : S ⊆ sectionBox (dim a (first a)) L)
    (i : Fin (blocks a)) (ne : i ≠ first a) (hs : 0 < s) (hw : s*L ≤ 1/2000) :
    (∀ x, 0 ≤ fixedLater a L i s x) ∧ Integrable (fixedLater a L i s) ∧
    (∫ x, fixedLater a L i s x) = s^(dim a i) * usual a S L i := by
  have hu := (unchanged_control big inner outer i).1.control (List.get_mem _ _)
  have hreg : blockRegion a S L i = Compact.Slice.cube (dim a i) L := dif_neg ne
  have hp := suffix_turns (fun _ : Fin (dim a i) => s) (fun _ => hs) L
    (fun _ => by linarith only [hw])
  simp only [prod_const,card_univ,Fintype.card_fin] at hp
  rw [usual,hreg]
  refine ⟨fun x => Set.indicator_nonneg (fun _ _ => hu.nn _) x,?_⟩
  have hm : Measurable (fun x : T (dim a i) => unchanged a L i (fun j => rel (x j) / s)) :=
    (unchanged_measurable big inner outer i).comp
      (measurable_pi_lambda _ fun j => (fixed_rel_measurable.comp (measurable_pi_apply j)).div_const s)
  have hi := hu.finite
  rw [hreg] at hi
  apply fixed_map (pow_pos hs _) (sector_measurable _) hp hm hi
  filter_upwards [ae_restrict_mem (cube_compact (dim a i) L).measurableSet] with x hx
  congr 1
  funext j
  change rel (↑(s * x j) : UnitAddCircle) / s = x j
  rw [fixed_rel_small, mul_div_cancel_left₀ _ hs.ne']
  rw [abs_mul,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (cube_iff.mp hx j) hs.le).trans hw


def topFull (D : Angles a) : Set (T (topDim a+1)) :=
  {x | x ∈ D.narrow ∧ ∀ i, dist (x i) (D.centre x) < D.b}

def fixedTop (D : Angles a) (L t : ℝ) : T (topDim a+1) → ℝ :=
  (topFull D).indicator
    (fun x => unchanged a L (first a) (fun j => D.relative x j.succ / t))

theorem topFull_measurable (D : Angles a) : MeasurableSet (topFull D) := by
  unfold topFull
  rw [Set.setOf_and,Set.setOf_forall]
  exact D.narrow_open.measurableSet.inter (MeasurableSet.iInter fun i =>
    measurableSet_lt ((measurable_pi_apply i).dist D.centre_measurable) measurable_const)

theorem topFull_core (D : Angles a) (x : T (topDim a+1)) :
    x ∈ topFull D ↔ (x,0) ∈ D.core (fun _ => 1) := by
  simp [topFull,Input.core]

theorem topFull_slice (D : Angles a) :
    Stage.Volume.slice D (fun _ => 1) 0 = topDomain D := by
  ext x
  simp [Stage.Volume.slice,topDomain]

theorem topFull_preimage (D : Angles a) (t : ℝ) :
    retained t ⁻¹' topFull D ∩ (Set.univ ×ˢ topSource t (topDim a)) =
      Set.univ ×ˢ traceRegion D t := by
  ext z
  simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_prod,Set.mem_univ,true_and,
    retained_eq,topFull_core]
  constructor
  · rintro ⟨h,hz⟩
    have b : stretch (fun _ => t) z.2 ∈ domain (topDim a) := hz
    have p := (core_pullback D (fun _ => 1) 0 b (spin t z)).mp h
    rw [topFull_slice] at p
    exact p
  · intro h
    have hs : stretch (fun _ => t) z.2 ∈ Stage.Volume.slice D (fun _ => 1) 0 := by
      rw [topFull_slice]
      exact h
    have b := slice_subset D (fun _ => 1) 0 hs
    exact ⟨(core_pullback D (fun _ => 1) 0 b (spin t z)).mpr hs,b⟩

theorem topFull_push (D : Angles a) (ht : 0 < t) :
    MeasurePreserving (retained (d:=topDim a) t)
      (ENNReal.ofReal (topScale t (topDim a)) •
        volume.prod (volume.restrict (traceRegion D t))) (volume.restrict (topFull D)) := by
  have v := retained_push (d:=topDim a) ht
  have ms := topFull_measurable D
  have h := v.restrict_preimage ms
  have e (A : Set (R (topDim a))) :
      (volume : Measure UnitAddCircle).prod (volume.restrict A) =
        (volume.prod volume).restrict (Set.univ ×ˢ A) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [scale_product,e,Measure.restrict_smul,Measure.restrict_restrict (v.measurable ms),
      topFull_preimage,← e] at h
  exact h


theorem topFull_relative (D : Angles a) (ht : 0 < t)
    (z : UnitAddCircle × R (topDim a)) (hz : z.2 ∈ traceRegion D t) :
    (fun j : Fin (topDim a) => D.relative (retained t z) j.succ / t) = z.2 := by
  have hs : stretch (fun _ => t) z.2 ∈ Stage.Volume.slice D (fun _ => 1) 0 := by
    rw [topFull_slice]
    exact hz
  have b := slice_subset D (fun _ => 1) 0 hs
  have h := (core_pullback D (fun _ => 1) 0 b (spin t z)).mpr hs
  have p := D.core_repr h
  have v := relative_eq b p.1.1 D.small.small p.1.2.2.1
    (u:=(rel (D.centre (centred (stretch (fun _ => t) z.2) (spin t z))):UnitAddCircle))
    (t:=spin t z) (congrArg Prod.fst p.2)
  rw [retained_eq,v]
  funext j
  simp only [restorePair_succ,zero_div,add_zero]
  exact mul_div_cancel_left₀ _ ht.ne'

theorem fixedTop_bound (D : Angles a) (big : 10^6 ≤ L) (ht : 0 < t) (db : D.b = t*L) :
    (∀ x, 0 ≤ fixedTop D L t x) ∧ Integrable (fixedTop D L t) ∧
    (∫ x, fixedTop D L t x) = topScale t (topDim a) * usual a (traceRegion D t) L (first a) := by
  obtain ⟨inner,outer⟩ := trace_boxes D ht db
  have hu := (unchanged_control (a:=a) big inner outer (first a)).1.control (List.get_mem _ _)
  have hreg : blockRegion a (traceRegion D t) L (first a) = traceRegion D t := by simp [blockRegion]
  let F := unchanged a L (first a)
  let G := fun x : T (topDim a+1) => F (fun j => D.relative x j.succ / t)
  let μ := (volume : Measure UnitAddCircle)
  let ν := (volume : Measure (R (topDim a))).restrict (traceRegion D t)
  have hm : Measurable G :=
    (unchanged_measurable big inner outer (first a)).comp
      (measurable_pi_lambda _ fun j =>
        (fixed_rel_measurable.comp ((measurable_pi_apply j.succ).sub D.centre_measurable)).div_const t)
  have hi := hu.finite
  rw [hreg] at hi
  have hprod : Integrable (fun x : UnitAddCircle × R (topDim a) => F x.2) (μ.prod ν) := by
    simpa only [one_mul] using (integrable_const (μ:=μ) (1:ℝ)).mul_prod hi
  have he : ∀ᵐ z ∂μ.prod ν, G (retained t z) = F z.2 := by
    have hs : MeasurableSet (traceRegion D t) :=
      (stretch (fun _ => t)).continuous_of_finiteDimensional.measurable (top_measurable D)
    have hmem : ∀ᵐ z ∂μ.prod ν, z.2 ∈ traceRegion D t :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hs)
    filter_upwards [hmem] with z hz
    unfold G
    rw [topFull_relative D ht z hz]
  have hp : 0 < topScale t (topDim a) := by unfold topScale; positivity
  have u := fixed_map hp (topFull_measurable D) (topFull_push D ht) hm hprod he
  refine ⟨fun x => Set.indicator_nonneg (fun _ _ => hu.nn _) x,u.1,?_⟩
  rw [fixedTop,u.2,integral_fun_snd,usual,hreg]
  simp [Measure.real,μ,ν,F]


#print axioms fixedLater_bound
#print axioms topFull_push
#print axioms fixedTop_bound
end OPAC038.Torus.Iterated.Fitted.Outside
