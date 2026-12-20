import FittedCore

/-!
# Recovering the product of all block partition functions

No separability of the final test function is required. The same density
calculation works for the complex exponential and for its absolute value.
-/

noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Torus.Iterated.Fitted
open PhaseSum Compact Compact.Powers Compact.Slice Shift

section Density
variable {n : ℕ} {E : Fin n → Type} [∀ i, MeasurableSpace (E i)]
    (ν μ : (i : Fin n) → Measure (E i))
    [∀ i, SigmaFinite (ν i)] [∀ i, SigmaFinite (μ i)]

theorem product_density (w : (i : Fin n) → E i → ℝ)
    (hi : ∀ i, Integrable (w i) (ν i)) (hn : ∀ i x, 0 ≤ w i x)
    (he : ∀ i, μ i = (ν i).withDensity (fun x => ENNReal.ofReal (w i x))) :
    Measure.pi μ = (Measure.pi ν).withDensity
      (fun x => ENNReal.ofReal (∏ i, w i (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi]
  letI : ∀ i, MeasureSpace (E i) := fun i => {volume := (ν i).restrict (s i)}
  letI : ∀ i, SigmaFinite (volume : Measure (E i)) :=
    fun i => inferInstanceAs (SigmaFinite ((ν i).restrict (s i)))
  have gi : ∀ i, Integrable (w i) := fun i => (hi i).integrableOn
  have pos (x : (i : Fin n) → E i) : 0 ≤ ∏ i, w i (x i) :=
    prod_nonneg fun i _ => hn i _
  change (∫⁻ x : (i : Fin n) → E i, ENNReal.ofReal (∏ i, w i (x i))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep gi) (ae_of_all _ pos),
    integral_fintype_prod_eq_prod (Fin n) w,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hn i))]
  apply prod_congr rfl
  intro i _
  rw [he i,withDensity_apply _ (hs i),← ofReal_integral_eq_lintegral_ofReal
    (show Integrable (w i) ((ν i).restrict (s i)) from gi i) (ae_of_all _ (hn i))]
  rfl

theorem product_normalisation (W : (i : Fin n) → E i → ℝ)
    (hm : ∀ i, Measurable (W i)) (hi : ∀ i, Integrable (W i) (ν i))
    (hn : ∀ i x, 0 ≤ W i x) (hp : ∀ i, 0 < ∫ x, W i x ∂ν i)
    (he : ∀ i, μ i = normalised (ν i) (W i))
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (f : ((i : Fin n) → E i) → G) :
    (∫ x, (∏ i, W i (x i)) • f x ∂Measure.pi ν) =
      (∏ i, ∫ y, W i y ∂ν i) • (∫ x, f x ∂Measure.pi μ) := by
  let z := fun i => ∫ y, W i y ∂ν i
  let w := fun i y => W i y / z i
  have nn (i y) : 0 ≤ w i y := div_nonneg (hn i y) (hp i).le
  have meas : Measurable (fun x : (i : Fin n) → E i => ∏ i, w i (x i)) :=
    Finset.measurable_prod univ fun i _ => ((hm i).div_const (z i)).comp (measurable_pi_apply i)
  rw [product_density ν μ w (fun i => (hi i).div_const _) nn he,
    integral_withDensity_eq_integral_toReal_smul meas.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (prod_nonneg fun i _ => nn i (x i)),smul_smul,← Finset.prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => (mul_div_cancel₀ (W i (x i)) (hp i).ne').symm

end Density

section FittedBlocks
variable (a : Sample) (A : Set (Coord a (first a))) (R : ℝ)

def blockRegion (i : Fin (blocks a)) : Set (Coord a i) :=
  if h : i = first a then h.symm ▸ A else cube (dim a i) R

def blockWeight (i : Fin (blocks a)) (x : Coord a i) : ℝ :=
  if i = first a then Slice.weight (dim a i + 1) (restorePair (0,x))
  else Slice.weight (dim a i) x

def region : Set (Product a) := Set.univ.pi (blockRegion a A R)
def jointWeight (x : Product a) := ∏ i, blockWeight a i (x i)
def partitionProduct := ∏ i, ∫ x in blockRegion a A R i, blockWeight a i x

theorem block_properties (big : 10^6 ≤ R)
    (inner : sectionBox (dim a (first a)) (R/32) ⊆ A)
    (outer : A ⊆ sectionBox (dim a (first a)) R) (i : Fin (blocks a)) :
    Measurable (blockWeight a i) ∧
    IntegrableOn (blockWeight a i) (blockRegion a A R i) ∧
    (∀ x, 0 ≤ blockWeight a i x) ∧
    (0 < ∫ x in blockRegion a A R i, blockWeight a i x) ∧
    coordinateLaw (dim a) (first a) A R i =
      normalised (volume.restrict (blockRegion a A R i)) (blockWeight a i) := by
  by_cases h : i = first a
  · subst i
    have t := zero_slice_control big inner outer
    simp only [blockWeight,blockRegion,coordinateLaw,if_pos rfl,dif_pos rfl]
    exact ⟨((Slice.weight_cont _).comp (section_cont _)).measurable,
      (section_integrable _ R).mono_set outer,fun _ => Slice.weight_nonneg _ _,t.1,rfl⟩
  · have bw : blockWeight a i = Slice.weight (dim a i) := by
      funext x
      exact if_neg h
    rw [bw,blockRegion,coordinateLaw,dif_neg h,dif_neg h]
    have pn := dim_pos a i h
    have lo : cube (dim a i) (R/64) ⊆ cube (dim a i) R :=
      fun _ hx => cube_iff.mpr fun j => (cube_iff.mp hx j).trans (by linarith)
    have wi := (Slice.weight_cont (dim a i)).continuousOn.integrableOn_compact
      (μ:=volume) (cube_compact (dim a i) R)
    have mono := setIntegral_mono_set wi (ae_of_all _ (Slice.weight_nonneg (dim a i)))
      (ae_of_all _ fun _ hx => lo hx)
    have z := gaussian_pos pn (by linarith : 1 ≤ 3*R) (dim a i)
    have mass := (cube_mass big pn).trans
      (mul_le_mul_of_nonneg_left mono (by norm_num : (0:ℝ) ≤ 6))
    have p : 0 < ∫ x in cube (dim a i) R, Slice.weight (dim a i) x := by linarith only [mass,z]
    exact ⟨(Slice.weight_cont _).measurable,wi,Slice.weight_nonneg _,p,rfl⟩

theorem partition_pos (big : 10^6 ≤ R)
    (inner : sectionBox (dim a (first a)) (R/32) ⊆ A)
    (outer : A ⊆ sectionBox (dim a (first a)) R) :
    0 < partitionProduct a A R :=
  prod_pos fun i _ => (block_properties a A R big inner outer i).2.2.2.1

theorem block_integral (big : 10^6 ≤ R)
    (inner : sectionBox (dim a (first a)) (R/32) ⊆ A)
    (outer : A ⊆ sectionBox (dim a (first a)) R)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (f : Product a → G) :
    (∫ x in region a A R, jointWeight a x • f x) = partitionProduct a A R •
      (∫ x, f x ∂Measure.pi (coordinateLaw (dim a) (first a) A R)) := by
  let ν := fun i => (volume : Measure (Coord a i)).restrict (blockRegion a A R i)
  let μ := coordinateLaw (dim a) (first a) A R
  letI : ∀ i, SigmaFinite (ν i) := fun i => inferInstanceAs
    (SigmaFinite ((volume : Measure (Coord a i)).restrict (blockRegion a A R i)))
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (coordinate_reference _ _ _ _ big inner outer (dim_pos a) i).prob
  have h := block_properties a A R big inner outer
  have eq : (volume : Measure (Product a)).restrict (region a A R) = Measure.pi ν :=
    Measure.restrict_pi_pi (fun i => (volume : Measure (Coord a i))) (blockRegion a A R)
  rw [eq]
  exact product_normalisation ν μ (blockWeight a) (fun i => (h i).1)
    (fun i => (h i).2.1) (fun i => (h i).2.2.1) (fun i => (h i).2.2.2.1)
    (fun i => (h i).2.2.2.2) f

end FittedBlocks

variable (a : Sample)
variable {Ω : Type} [MeasureSpace Ω]
/-- Raw pushforward identities. c contains all scalar prefactors apart from
    the partition functions of the compact reference blocks. -/
structure RawFormula (B : ℝ) (F : Ω → ℂ) (C : Set Ω) (c : ℝ) where
  R : ℝ
  large : 10^6 ≤ R
  A : Set (Coord a (first a))
  inner : sectionBox (dim a (first a)) (R/32) ⊆ A
  outer : A ⊆ sectionBox (dim a (first a)) R
  slice : (i : Fin (blocks a)) → Coord a i → ℂ
  Z : Product a → ℂ
  meas : ∀ i, Measurable (slice i)
  measZ : Measurable Z
  local_error : ∀ i x, ‖slice i x‖ ≤ u a B * coordinateEnvelope (dim a) (first a) R i x
  residual : ∀ x, 100001 * ‖Z x - ∑ i,
      centre (coordinateLaw (dim a) (first a) A R i) (slice i) (x i)‖ ≤
      ∑ i, err a B * (coordinateEnvelope (dim a) (first a) R i (x i) + 180)
  raw_re : (∫ x in C, F x).re =
      c * (∫ x in region a A R, jointWeight a x • Complex.exp (Z x)).re
  raw_norm : (∫ x in C, ‖F x‖) =
      c * (∫ x in region a A R, jointWeight a x * ‖Complex.exp (Z x)‖)

variable {a} {B c : ℝ} {F : Ω → ℂ} {C : Set Ω}

theorem RawFormula.positive (h : RawFormula a B F C c) (hc : 0 < c) :
    0 < c * partitionProduct a h.A h.R :=
  mul_pos hc (partition_pos a h.A h.R h.large h.inner h.outer)

def RawFormula.normalise (h : RawFormula a B F C c) :
    Formula a B F C (c * partitionProduct a h.A h.R) where
  R := h.R
  large := h.large
  A := h.A
  inner := h.inner
  outer := h.outer
  slice := h.slice
  Z := h.Z
  meas := h.meas
  measZ := h.measZ
  local_error := h.local_error
  residual := h.residual
  eq_re := by
    have eq := block_integral a h.A h.R h.large h.inner h.outer (fun x => Complex.exp (h.Z x))
    rw [h.raw_re,eq,Complex.smul_re,smul_eq_mul,mul_assoc]
  eq_norm := by
    have eq := block_integral a h.A h.R h.large h.inner h.outer (fun x => ‖Complex.exp (h.Z x)‖)
    simp only [smul_eq_mul] at eq
    rw [h.raw_norm,eq,mul_assoc]

#print axioms product_density
#print axioms product_normalisation
#print axioms block_properties
#print axioms partition_pos
#print axioms block_integral
#print axioms RawFormula.positive
#print axioms RawFormula.normalise
end OPAC038.Torus.Iterated.Fitted
