import OutsideNormalise
import ScaledCore

/-!
# Angular volume after deleting labelled coordinates

The retained top labels have two natural variables: their centred
differences and a single rotation. The deleted angles remain independent
circles. Their coordinates can be taken relative to the retained mean
without carrying any extra volume factor.
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
local instance circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
variable {d k m p : ℕ}

/-- Exact measure change for all retained scales, before taking periods. -/
theorem stretch_push (s : R d) (hs : ∀ i, 0 < s i) {A : Set (R d)} (ha : MeasurableSet A) :
    MeasurePreserving (stretch s) (ENNReal.ofReal (∏ i, s i) •
      volume.restrict (stretch s ⁻¹' A)) (volume.restrict A) := by
  have hp := prod_pos (s := (univ : Finset (Fin d))) (fun i _ => hs i)
  have ne : LinearMap.det (stretch s) ≠ 0 := by rw [stretch_det];exact hp.ne'
  have h := (stretch_emb hs).measurable
  refine ⟨h,?_⟩
  rw [Measure.map_smul,← Measure.restrict_map h ha,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume ne,
    stretch_det,Measure.restrict_smul,smul_smul,abs_of_pos (inv_pos.mpr hp),
    ← ENNReal.ofReal_mul hp.le,mul_inv_cancel₀ hp.ne',ENNReal.ofReal_one,one_smul]

/-- Coordinate order is arbitrary, even when the deleted labels are
scattered throughout the block. -/
def join (e : Fin k ≃ Fin p ⊕ Fin m) : T p × T m ≃ᵐ T k :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin m => UnitAddCircle)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin k => UnitAddCircle) e.symm)

theorem join_push (e : Fin k ≃ Fin p ⊕ Fin m) : MeasurePreserving (join e) := by
  exact (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin p ⊕ Fin m => UnitAddCircle)).trans
      (volume_measurePreserving_piCongrLeft (fun _ : Fin k => UnitAddCircle) e.symm)

def topSource (t : ℝ) (d : ℕ) : Set (R d) := stretch (fun _ => t) ⁻¹' domain d

def topScale (t : ℝ) (d : ℕ) : ℝ := ((d:ℝ)+1) * t^d

def retained (t : ℝ) (z : UnitAddCircle × R d) : T (d+1) :=
  rotate d (z.1, Clipped.turns (differences d (stretch (fun _ => t) z.2)))

theorem retained_push {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (retained (d:=d) t)
      (volume.prod (ENNReal.ofReal (topScale t d) • volume.restrict (topSource t d))) volume := by
  have h1 := stretch_push (fun _ => t) (fun _ => ht) (domain_measurable d)
  have h2 := (turns_preserving d).comp (differences_preserving d)
  have h : MeasurePreserving
      (fun y : R d => Clipped.turns (differences d (stretch (fun _ => t) y)))
      (ENNReal.ofReal (topScale t d) • volume.restrict (topSource t d)) volume := by
    refine ⟨h2.measurable.comp h1.measurable,?_⟩
    have m1 := h1.map_eq
    simp only [prod_const,card_univ,Fintype.card_fin] at m1
    unfold topSource topScale
    rw [ENNReal.ofReal_mul (by positivity),← smul_smul]
    change Measure.map ((Clipped.turns ∘ differences d) ∘ stretch (fun _ => t)) _ = _
    rw [← Measure.map_map h2.measurable h1.measurable, Measure.map_smul,m1]
    exact h2.map_eq
  exact (rotate_preserving d).comp ((MeasurePreserving.id volume).prod h)

theorem scale_product {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (c : ENNReal) :
    μ.prod (c • ν) = c • μ.prod ν := by
  ext S hS
  rw [Measure.prod_apply_symm hS,Measure.smul_apply,Measure.prod_apply_symm hS,
    lintegral_smul_measure]

/-- A deleted top angle is measured from this retained mean. -/
def spin (t : ℝ) (z : UnitAddCircle × R d) : UnitAddCircle :=
  z.1 - Clipped.turns (Compact.Slice.restorePair (0,stretch (fun _ => t) z.2)) 0

theorem spin_measurable (t : ℝ) : Measurable (spin (d:=d) t) := by
  have h : Continuous (fun z : UnitAddCircle × R d => Compact.Slice.restorePair
      (0,stretch (fun _ => t) z.2)) :=
    (Compact.Slice.level_cont 0 d).comp
      ((stretch _).continuous_of_finiteDimensional.comp continuous_snd)
  have r : Continuous (spin (d:=d) t) := continuous_fst.sub
    ((continuous_apply 0).comp (Mollify.turns_lip.continuous.comp h))
  exact r.measurable

theorem retained_eq (t : ℝ) (z : UnitAddCircle × R d) :
    retained t z = centred (stretch (fun _ => t) z.2) (spin t z) :=
  rotate_centred _ _

abbrev Raw (d m : ℕ) := UnitAddCircle × T m × R d

def injectTop (e : Fin k ≃ Fin (d+1) ⊕ Fin m) (t : ℝ) (w : Raw d m) : T k :=
  join e (retained t (w.1,w.2.2), (fun _ => spin t (w.1,w.2.2)) + w.2.1)

def topStrip (d m : ℕ) (t : ℝ) : Set (Raw d m) :=
  Set.univ ×ˢ (Set.univ ×ˢ topSource t d)

/-- This is a real volume identity on each full retained-difference
fundamental domain, for every choice and ordering of retained labels.
The factor is the retained count times t to the free retained dimension.
Every deleted coordinate is integrated against its probability Haar law. -/
theorem top_push (e : Fin k ≃ Fin (d+1) ⊕ Fin m) {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (injectTop e t)
      (ENNReal.ofReal (topScale t d) • volume.restrict (topStrip d m t)) volume := by
  let u := (volume : Measure UnitAddCircle)
  let v := (volume : Measure (T m))
  let h := ENNReal.ofReal (topScale t d)
  let ν := volume.restrict (topSource t d)
  have h1 : MeasurePreserving (fun z : (UnitAddCircle × R d) × T m =>
      (retained t z.1,(fun _ => spin t z.1) + z.2))
      ((u.prod (h • ν)).prod v) (volume.prod volume) := by
    refine (retained_push ht).skew_product
      (g := fun w y => (fun _ => spin t w) + y) ?_ ?_
    · have hspin : Measurable (fun z : (UnitAddCircle × R d) × T m =>
          fun _ : Fin m => spin t z.1) :=
        measurable_pi_lambda _ fun _ => (spin_measurable _).comp measurable_fst
      exact hspin.add measurable_snd
    · exact ae_of_all _ fun _ => map_add_left_eq_self volume _
  have h2 := ((MeasurePreserving.id u).prod
      (measurePreserving_swap (μ:=v) (ν:=h • ν)))
  have h3 := (measurePreserving_prodAssoc u (h • ν) v).symm
      (MeasurableEquiv.prodAssoc : (UnitAddCircle × R d) × T m ≃ᵐ UnitAddCircle × R d × T m)
  have all : MeasurePreserving (injectTop e t) (u.prod (v.prod (h • ν))) volume :=
    (join_push e).comp (h1.comp (h3.comp h2))
  have base : u.prod (v.prod ν) = volume.restrict (topStrip d m t) := by
    unfold topStrip u v ν
    rw [volume_eq_prod,volume_eq_prod (α:=T m) (β:=R d),← Measure.prod_restrict,
      ← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_univ]
  rw [scale_product v ν h,scale_product u _ h,base] at all
  exact all

/-- For the volume domination needed by the compact bound, extend the
source beyond the fundamental region. Only an upper measure is needed. -/
theorem top_domination (e : Fin k ≃ Fin (d+1) ⊕ Fin m) {t : ℝ} (ht : 0 < t)
    (s : Set (T k)) :
    (volume : Measure (T k)).restrict s ≤
      ENNReal.ofReal (topScale t d) • Measure.map (injectTop e t) volume := by
  have mp := top_push e ht
  have lhs : (volume : Measure (T k)).restrict s ≤ volume := Measure.restrict_le_self
  apply lhs.trans
  calc
    _ = Measure.map (injectTop e t) (ENNReal.ofReal (topScale t d) •
        volume.restrict (topStrip d m t)) := mp.map_eq.symm
    _ ≤ Measure.map (injectTop e t) (ENNReal.ofReal (topScale t d) • volume) :=
      by
        rw [← Measure.restrict_smul]
        exact Measure.map_mono Measure.restrict_le_self mp.measurable
    _ = _ := Measure.map_smul _ _ _

/-- Cut off the other lifts of the same circle point. The fallback
point can be any point off the current tile, for example the origin
when the chosen label set has a genuine top outlier. -/
def singleLift (e : Fin k ≃ Fin (d+1) ⊕ Fin m) (t : ℝ) (fallback : T k)
    (x : Raw d m) : T k := by
  classical
  exact if x ∈ topStrip d m t then injectTop e t x else fallback

theorem singleLift_domination (e : Fin k ≃ Fin (d+1) ⊕ Fin m) {t : ℝ}
    (ht : 0 < t) (fallback : T k) (s : Set (T k)) :
    Measurable (singleLift e t fallback) ∧
    (volume : Measure (T k)).restrict s ≤
      ENNReal.ofReal (topScale t d) • Measure.map (singleLift e t fallback) volume := by
  classical
  have sub : MeasurableSet (topStrip d m t) :=
    MeasurableSet.univ.prod (MeasurableSet.univ.prod
      ((stretch_emb (fun _ : Fin d => ht)).measurable (domain_measurable d)))
  have h := top_push e ht
  have me : Measurable (singleLift e t fallback) :=
    h.measurable.ite sub measurable_const
  have eq : injectTop e t =ᵐ[volume.restrict (topStrip d m t)] singleLift e t fallback := by
    filter_upwards [ae_restrict_mem sub] with z hz
    simp [singleLift,hz]
  have v := h.map_eq
  rw [Measure.map_smul,Measure.map_congr eq] at v
  refine ⟨me,Measure.restrict_le_self.trans ?_⟩
  calc
    _ = ENNReal.ofReal (topScale t d) •
      Measure.map (singleLift e t fallback) (volume.restrict (topStrip d m t)) := v.symm
    _ ≤ _ := by
      rw [← Measure.map_smul,← Measure.map_smul,← Measure.restrict_smul]
      exact Measure.map_mono Measure.restrict_le_self me

def sector (w : Fin p → ℝ) := {x : T p | ∀ i, dist (x i) 0 < w i}

theorem sector_measurable (w : Fin p → ℝ) : MeasurableSet (sector w) := by
  unfold sector
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun i =>
    (isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const).measurableSet

theorem suffix_turns (s : R p) (hs : ∀ i, 0 < s i)
    (L : ℝ) (hw : ∀ i, s i * L ≤ 1/2) :
    MeasurePreserving (fun y => Clipped.turns (stretch s y))
      (ENNReal.ofReal (∏ i, s i) • volume.restrict (Compact.Slice.cube p L))
      (volume.restrict (sector (fun i => s i * L))) := by
  let w := fun i => s i * L
  have id : Clipped.turns ⁻¹' sector w ∩ cube p = laterDomain w := by
    ext x
    constructor
    · rintro ⟨h,hx⟩ i
      rw [← later_dist hx i]
      exact h i
    · intro h
      have hx := later_subset hw h
      refine ⟨?_,hx⟩
      intro i
      rw [later_dist hx i]
      exact h i
  have mp := (turns_preserving p).restrict_preimage (sector_measurable w)
  rw [Measure.restrict_restrict ((turns_preserving p).measurable (sector_measurable w)),id] at mp
  have a := stretch_push s hs (later_measurable (fun i => s i * L))
  rw [later_cube s hs L] at a
  exact mp.comp a

def suffixRegion (e : Fin k ≃ Fin p ⊕ Fin m) (w : R p) : Set (T k) :=
  (join e).symm ⁻¹' (sector w ×ˢ Set.univ)

def injectSuffix (e : Fin k ≃ Fin p ⊕ Fin m) (s : R p) (z : T m × R p) :=
  join e (Clipped.turns (stretch s z.2),z.1)

/-- No cost for deleted coordinates. The retained-scale product is exact,
and there is no combinatorial multiplicity even for scattered labels. -/
theorem suffix_push (e : Fin k ≃ Fin p ⊕ Fin m) (s : R p) (hs : ∀ i, 0 < s i)
    (L : ℝ) (hw : ∀ i, s i * L ≤ 1/2) :
    MeasurePreserving (injectSuffix e s)
      (ENNReal.ofReal (∏ i, s i) •
       (volume.prod (volume.restrict (Compact.Slice.cube p L))))
      (volume.restrict (suffixRegion e (fun i => s i * L))) := by
  let w := fun i => s i * L
  have ms : MeasurableSet (suffixRegion e w) := (join e).symm.measurable
      ((sector_measurable _).prod MeasurableSet.univ)
  have j := (join_push e).restrict_preimage ms
  have z : join e ⁻¹' suffixRegion e w = sector w ×ˢ Set.univ := by
    ext y
    simp [suffixRegion]
  rw [z,volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ] at j
  rw [← scale_product]
  exact j.comp (((suffix_turns s hs L hw).prod (MeasurePreserving.id volume)).comp
    measurePreserving_swap)
#print axioms stretch_push
#print axioms join_push
#print axioms retained_push
#print axioms top_push
#print axioms top_domination
#print axioms singleLift_domination
#print axioms suffix_turns
#print axioms suffix_push
end OPAC038.Torus.Iterated.Fitted.Outside
