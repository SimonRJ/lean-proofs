import OutsideSlices

/-!
# From pointwise substitutions on the deleted sets to Fitted.remaining

Every factor in a deleted reference comes from an explicit model. A model
may use a product of different compact blocks, an unused probability
coordinate, or a moving first-block slice. The hypotheses are pointwise
comparisons and domination of volume, without integral comparisons of
the transformed torus densities.
-/


noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Compact Compact.Slice

variable {a : Sample} {w v A B : ℝ}
variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure Y} {ν : Measure Z} {F : Y → ℝ} {G : Z → ℝ}


/-- Building blocks at a prescribed full rank and deletion count.
A common factor is allowed only at zero deletions. -/
inductive Block (a : Sample) :
    ℕ → ℕ → {Y : Type} → [MeasurableSpace Y] → Measure Y → (Y → ℝ) → ℝ → Prop where
  | fixed {k : ℕ} {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {F : Y → ℝ}
      (nn : ∀ y, 0 ≤ F y) (hi : Integrable F μ) :
      Block a k 0 μ F (∫ y, F y ∂μ)
  | box {k p m : ℕ} {R t : ℝ} (eq : p+m = k) (pos : 1 ≤ m)
      (big : 10^6 ≤ R) (lo : 0 ≤ t) (hi : t ≤ 1/2304) :
      Block a k m (volume.restrict (cube p R)) (ordinary k p m R t) (boxMass k R)
  | moving {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
      {m d : ℕ} {R t : ℝ} (u : Fin m → Y → ℝ)
      (hu : ∀ i, Measurable (u i)) (cap : ∀ i y, |u i y| ≤ R)
      (eq : d+1+m = top a) (pos : 1 ≤ m) (near : 9*top a ≤ 10*(d+1))
      (big : 10^6 ≤ R) (lo : 0 ≤ t) (hi : t ≤ 1/2304) :
      Block a (top a) m (μ.prod volume)
        (fun y : Y × Vector d => slice (top a) d m R t (deletedTrace u y.1) y.2)
        (sliceMass (top a) R)

theorem Block.control {k m : ℕ} (h : Block a k m μ F A) (hk : k ∈ a.fittedPlan.ks) :
    Control a ((k:ℝ)*m) A μ F := by
  cases h with
  | fixed nn hi =>
    rw [Nat.cast_zero,mul_zero]
    exact Control.common nn hi
  | box eq pos big lo hi => exact box_control hk eq pos big lo hi
  | moving u hu cap eq pos near big lo hi =>
    exact clipped_slice u hu cap eq pos near big lo hi

/-- Include an arbitrary probability space of unresolved rotation and
deleted angles. Block sources may themselves contain deleted angles. -/
theorem family_labelled {E : Fin (blocks a) → Type} [∀ i, MeasurableSpace (E i)]
    (πm : (i : Fin (blocks a)) → Measure (E i)) [∀ i, SigmaFinite (πm i)]
    (H : (i : Fin (blocks a)) → E i → ℝ) {α : Fin (blocks a) → ℝ}
    (J : Deleted a)
    (h : ∀ i, Block a (a.fittedPlan.ks.get i) (removed (a:=a) J i) (πm i) (H i) (α i))
    [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    Control a (Iterated.price (a:=a) J) (c * ∏ i, α i) (μ.prod (Measure.pi πm))
      (fun y => c * ∏ i, H i (y.2 i)) := by
  have b := family πm H (fun i => (h i).control (List.get_mem _ _))
  have h0 : Control a 0 c μ (fun _ => c) := by
    simpa using (Control.common (a:=a) (μ:=μ) (F:=fun _ => c)
      (fun _ => hc) (integrable_const c))
  rw [price_eq J]
  simpa only [zero_add] using (h0.prod b)

variable {Ω : Type} [MeasureSpace Ω] {X : ℝ} {J : Deleted a} {V : Ω → ℝ}

/-- Multiplying the parametrising measure by a constant Jacobian and
dividing its pointwise majorant by the same constant leaves the compact
price unchanged. This prevents a lost angular volume factor. -/
theorem Control.rescale (h : Control a w A μ F) {κ : ℝ} (hp : 0 < κ) :
    Control a w A (ENNReal.ofReal κ • μ) (fun y => F y/κ) := by
  obtain ⟨D,c,v⟩ := h.comparison
  refine ⟨fun y => div_nonneg (h.nn _) hp.le,
    (h.finite.div_const κ).smul_measure ENNReal.ofReal_ne_top,D,c,?_⟩
  rw [integral_smul_measure,ENNReal.toReal_ofReal hp.le,smul_eq_mul,
    integral_div,mul_div_cancel₀ _ hp.ne']
  exact v

theorem Control.dominate_scaled (h : Control a w A μ F) {κ : ℝ} (hp : 0 < κ)
    (φ : Y → Z) (mφ : AEMeasurable φ μ)
    (cover : ν ≤ ENNReal.ofReal κ • Measure.map φ μ)
    (mg : Measurable G) (ng : ∀ z, 0 ≤ G z)
    (bound : ∀ᵐ y ∂μ, κ * G (φ y) ≤ exp w * F y) :
    Integrable G ν ∧ ∃ D, CompactComparison a w D A ∧ (∫ z, G z ∂ν) ≤ exp w * D := by
  have nz : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [← Measure.map_smul] at cover
  apply (h.rescale hp).dominate_map φ ((aemeasurable_smul_measure_iff nz).mpr mφ)
    cover mg ng
  apply (Measure.ae_smul_measure_iff nz).mpr
  filter_upwards [bound] with y hy
  rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm]
  exact hy

/-- The mapped volume of the source may overcount the tile. This permits
piecewise parametrisations without choosing an inverse on their overlap. -/
def Tile (a : Sample) (J : Deleted a) (X : ℝ) (V : Ω → ℝ) : Prop :=
  ∃ (s : Set Ω) (_hs : MeasurableSet s),
    (∀ z ∉ s, V z = 0) ∧
    (∀ z, 0 ≤ V z) ∧ Measurable V ∧
    ∃ (Y : Type) (_mY : MeasurableSpace Y) (μ : Measure Y) (_hp : IsProbabilityMeasure μ)
      (E : Fin (blocks a) → Type) (_mE : ∀ i, MeasurableSpace (E i))
      (πm : (i : Fin (blocks a)) → Measure (E i)) (_sigma : ∀ i, SigmaFinite (πm i))
      (H : (i : Fin (blocks a)) → E i → ℝ) (α : Fin (blocks a) → ℝ)
      (c κ : ℝ) (φ : Y × ((i : Fin (blocks a)) → E i) → Ω),
      (∀ i, Block a (a.fittedPlan.ks.get i) (removed (a:=a) J i) (πm i) (H i) (α i)) ∧
      0 ≤ c ∧ c * (∏ i, α i) ≤ X ∧ 0 < κ ∧
      AEMeasurable φ (μ.prod (Measure.pi πm)) ∧
      volume.restrict s ≤ ENNReal.ofReal κ • Measure.map φ (μ.prod (Measure.pi πm)) ∧
      ∀ᵐ y ∂(μ.prod (Measure.pi πm)),
        κ * V (φ y) ≤ exp (Iterated.price (a:=a) J) * (c * ∏ i, H i (y.2 i))

theorem Tile.bound (h : Tile a J X V) :
    (∀ z, 0 ≤ V z) ∧ Integrable V ∧
      ∃ D A, CompactComparison a (Iterated.price (a:=a) J) D A ∧
        (∫ z, V z) ≤ exp (Iterated.price (a:=a) J)*D ∧ A ≤ X := by
  obtain ⟨s,hs,hz,nn,me,Y,mY,μ,hp,E,mE,πm,sig,H,α,c,κ,φ,blocks,hc,hX,hκ,map,cover,test⟩ := h
  letI := mY
  letI := hp
  letI := mE
  letI := sig
  have all := family_labelled (μ:=μ) πm H J blocks hc
  obtain ⟨hi,D,b,le⟩ := all.dominate_scaled hκ φ map cover me nn test
  have exactV : s.indicator V = V := by
    funext z
    by_cases h : z ∈ s
    · exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_not_mem h,hz z h]
  refine ⟨nn,?_,D,_,b,?_,hX⟩
  · have hvi := (integrable_indicator_iff hs).mpr hi
    rwa [exactV] at hvi
  · rwa [← integral_indicator hs,exactV] at le

/-- The only torus hypotheses are the pointwise local test and the
coordinate data in Tile. No integrability hypothesis on V is required. -/
theorem remaining_of_tiles {C : Set Ω} {r : Ω → Deleted a → ℝ → Prop}
    (W : Deleted a → Ω → ℝ)
    (tiles : ∀ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), Tile a J X (W J))
    (test : ∀ᵐ z, z ∈ Cᶜ →
      ∃ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), r z J (W J z)) :
    remaining a C X r := by
  exact ⟨W,fun J h => (tiles J h).bound.1,fun J h => (tiles J h).bound.2.1,
    test,fun J h => (tiles J h).bound.2.2⟩

#print axioms Block.control
#print axioms family_labelled
#print axioms Control.rescale
#print axioms Control.dominate_scaled
#print axioms Tile.bound
#print axioms remaining_of_tiles
end OPAC038.Torus.Iterated.Fitted.Outside
