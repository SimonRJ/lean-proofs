import OutsideAssembly

noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Compact Compact.Slice

variable {a : Sample} {w v A B : ℝ}
variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure Y} {ν : Measure Z} {F : Y → ℝ} {G : Z → ℝ}


open PhaseSum Compact.Powers
variable {R c : ℝ} {S : Set (Coord a (first a))}

/-- The unnormalised mass corresponding to coordinateEnvelope for an
unchanged block. Factors on unchanged blocks do not have to be one. -/
def unchanged (a : Sample) (R : ℝ) (i : Fin (blocks a)) (x : Coord a i) :=
  blockWeight a i x * exp (coordinateEnvelope (dim a) (first a) R i x)

def original (a : Sample) (S : Set (Coord a (first a))) (R : ℝ) (i : Fin (blocks a)) :=
  ∫ x in blockRegion a S R i, blockWeight a i x

def usual (a : Sample) (S : Set (Coord a (first a))) (R : ℝ) (i : Fin (blocks a)) :=
  ∫ x in blockRegion a S R i, unchanged a R i x

/-- Exactly the three possibilities needed: a deleted box, a partially
deleted first block, or a retained block with the full fluctuation. -/
def Baseline (a : Sample) (S : Set (Coord a (first a))) (R : ℝ)
    (i : Fin (blocks a)) (α : ℝ) : Prop :=
  α = boxMass (a.fittedPlan.ks.get i) R ∨
  (i = first a ∧ α = sliceMass (top a) R) ∨
  α = usual a S R i

theorem unchanged_control (big : 10^6 ≤ R)
    (inner : sectionBox (dim a (first a)) (R/32) ⊆ S)
    (outer : S ⊆ sectionBox (dim a (first a)) R) (i : Fin (blocks a)) :
    Block a (a.fittedPlan.ks.get i) 0 (volume.restrict (blockRegion a S R i))
      (unchanged a R i) (usual a S R i) ∧ usual a S R i ≤ 180 * original a S R i := by
  obtain ⟨wm,wi,wn,wp,eq⟩ := block_properties a S R big inner outer i
  have h := coordinate_reference _ _ _ _ big inner outer (dim_pos a) i
  have ib := h.integrable
  have bd := h.bound
  rw [eq,normalised_formula _ wm wn wp] at bd
  refine ⟨.fixed (fun x => mul_nonneg (wn x) (exp_pos _).le) ?_,
    (div_le_iff₀ wp).mp bd⟩
  let z := ∫ x in blockRegion a S R i, blockWeight a i x
  have hz : 0 < z := wp
  have den := wm.div_const (∫ x in blockRegion a S R i, blockWeight a i x)
  rw [eq,normalised,integrable_withDensity_iff_integrable_smul' den.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at ib
  apply (ib.const_mul z).congr
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (div_nonneg (wn x) hz.le),smul_eq_mul,← mul_assoc,
    mul_div_cancel₀ _ hz.ne']
  rfl

theorem box_le_gaussian (k : ℕ) (big : 10^6 ≤ R) :
    boxMass k R ≤ Powers.Z (gaussian k (3*R)) k := by
  have h := integral_pm_gaussian k k (3*R) (fun x => delta x ^ 2)
  change Powers.Z (gaussian k (3*R)) k = ∫ x in cube k (3*R), Slice.weight k x at h
  rw [h]
  have hi := (Slice.weight_cont k).continuousOn.integrableOn_compact
    (μ:=volume) (cube_compact k (3*R))
  exact setIntegral_mono_set hi (ae_of_all _ (Slice.weight_nonneg _))
    (ae_of_all _ (fun x hx => cube_iff.mpr fun j => (cube_iff.mp hx j).trans (by linarith)))

theorem baseline_le (big : 10^6 ≤ R)
    (inner : sectionBox (dim a (first a)) (R/32) ⊆ S)
    (outer : S ⊆ sectionBox (dim a (first a)) R)
    {i : Fin (blocks a)} (u : Baseline a S R i A) :
    A ≤ 180 * original a S R i := by
  have h := block_properties a S R big inner outer i
  have hp : 0 < original a S R i := h.2.2.2.1
  have eq : top a = dim a (first a)+1 := (dim_top a).symm
  have firstk : a.fittedPlan.ks.get (first a) = top a := by rfl
  rcases u with rfl | ⟨rfl,rfl⟩ | rfl
  · by_cases he : i = first a
    · subst i
      rw [firstk,eq]
      apply (box_le_gaussian _ big).trans
      have b : Powers.Z (gaussian (dim a (first a)+1) (3*R)) (dim a (first a)+1) ≤
          6 * original a S R (first a) := by
        simpa only [original,blockRegion,dif_pos rfl,blockWeight,if_pos rfl] using
          (zero_slice_control big inner outer).2.1
      linarith only [hp,b]
    · have et : a.fittedPlan.ks.get i = dim a i := by rw [dim,if_neg he,Nat.sub_zero]
      have hab : boxMass (dim a i) R ≤ original a S R i := by
        have hi := (Slice.weight_cont (dim a i)).continuousOn.integrableOn_compact
          (μ:=volume) (cube_compact (dim a i) R)
        simp only [original,blockRegion,dif_neg he,blockWeight,if_neg he]
        exact setIntegral_mono_set hi (ae_of_all _ (Slice.weight_nonneg _))
          (ae_of_all _ (fun x hx => cube_iff.mpr fun j => (cube_iff.mp hx j).trans (by linarith)))
      rw [et]
      linarith only [hp,hab]
  · have hab : sliceMass (top a) R ≤ original a S R (first a) := by
      rw [eq,sliceMass,Nat.add_sub_cancel]
      simp only [original,blockRegion,dif_pos rfl,blockWeight,if_pos rfl]
      exact setIntegral_mono_set ((section_integrable _ _).mono_set outer)
        (ae_of_all _ fun _ => Slice.weight_nonneg _ _) (ae_of_all _ fun _ hx => inner hx)
    linarith only [hp,hab]
  · exact (unchanged_control big inner outer i).2
/-- The mapped volume of the source may overcount the tile. This permits
piecewise parametrisations without choosing an inverse on their overlap. -/
def SourceTile {Ω : Type} [MeasureSpace Ω] (a : Sample) (J : Deleted a)
    (S : Set (Coord a (first a))) (R c : ℝ) (V : Ω → ℝ) : Prop :=
  ∃ (s : Set Ω) (_hs : MeasurableSet s),
    (∀ z ∉ s, V z = 0) ∧
    (∀ z, 0 ≤ V z) ∧ Measurable V ∧
    ∃ (Y : Type) (_mY : MeasurableSpace Y) (μ : Measure Y) (_hp : IsProbabilityMeasure μ)
      (E : Fin (blocks a) → Type) (_mE : ∀ i, MeasurableSpace (E i))
      (πm : (i : Fin (blocks a)) → Measure (E i)) (_sigma : ∀ i, SigmaFinite (πm i))
      (H : (i : Fin (blocks a)) → E i → ℝ) (α : Fin (blocks a) → ℝ)
      (κ : ℝ) (φ : Y × ((i : Fin (blocks a)) → E i) → Ω),
      (∀ i, Block a (a.fittedPlan.ks.get i) (removed (a:=a) J i) (πm i) (H i) (α i)) ∧
      (∀ i, Baseline a S R i (α i)) ∧ 0 < κ ∧
      AEMeasurable φ (μ.prod (Measure.pi πm)) ∧
      volume.restrict s ≤ ENNReal.ofReal κ • Measure.map φ (μ.prod (Measure.pi πm)) ∧
      ∀ᵐ y ∂(μ.prod (Measure.pi πm)),
        κ * V (φ y) ≤ exp (Iterated.price (a:=a) J) * ((c/180^(blocks a)) * ∏ i, H i (y.2 i))


variable {Ω : Type} [MeasureSpace Ω]

theorem SourceTile.tile {V : Ω → ℝ} {J : Deleted a} (h : SourceTile a J S R c V)
    (big : 10^6 ≤ R) (hc : 0 ≤ c)
    (inner : sectionBox (dim a (first a)) (R/32) ⊆ S)
    (outer : S ⊆ sectionBox (dim a (first a)) R) :
    Tile a J (c * partitionProduct a S R) V := by
  obtain ⟨s,hs,hz,nn,me,Y,mY,μ,hp,E,mE,πm,sig,H,α,κ,φ,bl,bas,hκ,map,cover,test⟩ := h
  letI := mY
  letI := hp
  letI := mE
  letI := sig
  have an (i) : 0 ≤ α i := by
    obtain ⟨_,e,_⟩ := ((bl i).control (List.get_mem _ _)).comparison
    exact e.estimate.2.1
  have cmp : (∏ i, α i) ≤ ∏ i, 180 * original a S R i :=
    prod_le_prod (fun i _ => an i) (fun i _ => baseline_le big inner outer (bas i))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at cmp
  refine ⟨s,hs,hz,nn,me,Y,mY,μ,hp,E,mE,πm,sig,H,α,c/180^(blocks a),κ,φ,bl,
    by positivity,?_,hκ,map,cover,test⟩
  apply (mul_le_mul_of_nonneg_left cmp (show 0 ≤ c/180^(blocks a) by positivity)).trans
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : (180:ℝ)^(blocks a) ≠ 0)]
  exact le_rfl

/-- Every factor, including the cost of the blocks with no deletions,
is compared to the precise compact mass of the core. -/
theorem remaining_of_sources {C : Set Ω} {r : Ω → Deleted a → ℝ → Prop}
    (big : 10^6 ≤ R) (hc : 0 ≤ c)
    (inner : sectionBox (dim a (first a)) (R/32) ⊆ S)
    (outer : S ⊆ sectionBox (dim a (first a)) R)
    (W : Deleted a → Ω → ℝ)
    (tiles : ∀ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), SourceTile a J S R c (W J))
    (test : ∀ᵐ z, z ∈ Cᶜ →
      ∃ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), r z J (W J z)) :
    remaining a C (c * partitionProduct a S R) r :=
  remaining_of_tiles W (fun J h => (tiles J h).tile big hc inner outer) test

#print axioms unchanged_control
#print axioms box_le_gaussian
#print axioms baseline_le
#print axioms SourceTile.tile
#print axioms remaining_of_sources
/-- The price of every nonempty choice covers the moment constant
for all blocks, leaving at least exp(price/2) for other factors. -/
theorem moment_overhead {J : Deleted a}
    (hj : J ∈ Labels.choices (Labels.Label a.fittedPlan.ks)) :
    exp (Iterated.price (a:=a) J / 2) * 180^(blocks a) ≤ exp (Iterated.price (a:=a) J) := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hj).1
  have lb : 3 * Saddle.T a.M ≤ Iterated.price (a:=a) J := by
    have h := Labels.fitted_lower a.h a.S.toSampling a.g
      (Saddle.analyticHeights a.h a.S.toSampling a.g) _ (List.get_mem a.fittedPlan.ks i.1)
    unfold Iterated.price
    exact h.trans (single_le_sum (f:=fun j => (Labels.size a.fittedPlan.ks j : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hi)
  have hl := Saddle.large a.h a.S.toSampling
  obtain ⟨lo,cube3,cube1⟩ := Saddle.cube_facts hl
  have hl1 : 1 ≤ Saddle.T a.M := by linarith only [hl]
  have s : (blocks a : ℝ) * Growth.step a.M ^2 ≤ 60 := by
    apply (block_square a.h a.S.toSampling a.g
      (Saddle.analyticHeights a.h a.S.toSampling a.g)).trans
    exact div_le_self (by norm_num) (Real.one_le_rpow hl1 (by norm_num))
  have b : (blocks a : ℝ) ≤ 60 * Saddle.cube a.M ^2 := by
    have t := mul_le_mul_of_nonneg_right s (sq_nonneg (Saddle.cube a.M))
    rwa [mul_assoc,← mul_pow,cube1,one_pow,mul_one] at t
  have z : 8 * (blocks a:ℝ) ≤ Iterated.price (a:=a) J / 2 := by
    linarith only [b,lb,cube3,mul_le_mul_of_nonneg_right lo (sq_nonneg (Saddle.cube a.M)),
      sq_nonneg (Saddle.cube a.M)]
  have c : (180:ℝ) ≤ exp 8 := by
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ exp 1 by linarith only [Real.add_one_le_exp 1]) 8
    rw [← Real.exp_nat_mul] at e
    norm_num at e
    linarith only [e]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) c (blocks a))
    (exp_pos _).le).trans
  rw [← Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  linarith only [z]

#print axioms moment_overhead
end OPAC038.Torus.Iterated.Fitted.Outside
