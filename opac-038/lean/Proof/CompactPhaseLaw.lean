import PhaseSum
import SliceRelative

/-!
# Probability laws for the full compact blocks

The top law lives on the coordinates left after eliminating one variable
by the trace equation. Each other law uses the full size of its block.
The exponential envelope always uses the original compact ensemble's
centre, even after restricting to a smaller set and normalising again.
-/

noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Torus.Iterated.PhaseSum
open OPAC038.Compact OPAC038.Compact.Powers OPAC038.Compact.Slice

section Normalise
variable {E : Type} [MeasurableSpace E]

structure Reference (μ : Measure E) (Y : E → ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  measurable : Measurable Y
  nonneg : ∀ x, 0 ≤ Y x
  integrable : Integrable (fun x => exp (Y x)) μ
  bound : (∫ x, exp (Y x) ∂μ) ≤ 180

def normalised (μ : Measure E) (W : E → ℝ) : Measure E :=
  μ.withDensity (fun x => ENNReal.ofReal (W x / ∫ z, W z ∂μ))

theorem normalised_formula (μ : Measure E) {W : E → ℝ}
    (wm : Measurable W) (wn : ∀ x, 0 ≤ W x) (wp : 0 < ∫ x, W x ∂μ) (G : E → ℝ) :
    (∫ x, G x ∂normalised μ W) = (∫ x, W x * G x ∂μ) / ∫ x, W x ∂μ := by
  have m := wm.div_const (∫ z, W z ∂μ)
  rw [normalised,integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (div_nonneg (wn x) wp.le),smul_eq_mul,div_mul_eq_mul_div]

theorem normalised_reference (μ : Measure E) {W Y : E → ℝ}
    (wm : Measurable W) (wn : ∀ x, 0 ≤ W x) (wi : Integrable W μ)
    (wp : 0 < ∫ x, W x ∂μ) (ym : Measurable Y) (yn : ∀ x, 0 ≤ Y x)
    (i : Integrable (fun x => W x * exp (Y x)) μ)
    (b : (∫ x, W x * exp (Y x) ∂μ) ≤ 180 * (∫ x, W x ∂μ)) :
    Reference (normalised μ W) Y := by
  let z := ∫ x, W x ∂μ
  have hz : 0 < z := wp
  have m := wm.div_const z
  refine ⟨?_,ym,yn,?_,?_⟩
  · have pos : 0 ≤ᵐ[μ] (fun x => W x / z) := ae_of_all _ (fun x => div_nonneg (wn x) hz.le)
    constructor
    rw [normalised,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (wi.div_const z) pos,integral_div]
    change ENNReal.ofReal (z / z) = 1
    rw [div_self hz.ne',ENNReal.ofReal_one]
  · rw [normalised,integrable_withDensity_iff_integrable_smul' m.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    apply (i.div_const z).congr
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (div_nonneg (wn x) hz.le),smul_eq_mul,div_mul_eq_mul_div]
  · rw [normalised_formula μ wm wn wp]
    exact (div_le_iff₀ wp).mpr b

end Normalise

section Laws
variable {d N : ℕ} {R : ℝ}

def envelope (N : ℕ) (R : ℝ) (x : Fin N → ℝ) :=
  (clipped (gaussian N (3*R)) N R x)^2/1152

theorem envelope_nonneg (N : ℕ) (R : ℝ) (x : Fin N → ℝ) : 0 ≤ envelope N R x :=
  div_nonneg (sq_nonneg _) (by norm_num)

theorem envelope_measurable (pn : 1 ≤ N) (hr : 1 ≤ R) :
    Measurable (envelope N R) := by
  haveI := rank_probability pn hr pn
  have z := gaussian_pos pn (by linarith : 1 ≤ 3*R) N
  exact (((clipped_cont z (by linarith : 0 < R)).pow 2).div_const 1152).measurable

def topLaw (A : Set (Fin d → ℝ)) :=
  normalised (volume.restrict A) (fun v => Slice.weight (d+1) (restorePair (0,v)))

def topEnvelope (d : ℕ) (R : ℝ) (v : Fin d → ℝ) :=
  envelope (d+1) R (restorePair (0,v))

theorem top_reference (big : 10^6 ≤ R) {A : Set (Fin d → ℝ)}
    (inner : sectionBox d (R/32) ⊆ A) (outer : A ⊆ sectionBox d R) :
    Reference (topLaw A) (topEnvelope d R) := by
  have p := zero_slice_control big inner outer
  have m := (Slice.weight_cont (d+1) (p:=d+1)).comp (section_cont d)
  exact normalised_reference (volume.restrict A) m.measurable (fun _ => Slice.weight_nonneg _ _)
    ((section_integrable d R).mono_set outer) p.1
    ((envelope_measurable (Nat.succ_pos d) (by linarith : 1 ≤ R)).comp (section_cont d).measurable)
    (fun _ => envelope_nonneg _ _ _) p.2.2.1 p.2.2.2

def blockLaw (N : ℕ) (R : ℝ) :=
  normalised (volume.restrict (cube N R)) (Slice.weight N)

theorem block_reference (big : 10^6 ≤ R) (pn : 1 ≤ N) :
    Reference (blockLaw N R) (envelope N R) := by
  have hr : 1 ≤ R := by linarith
  have lo : cube N (R/64) ⊆ cube N R :=
    fun _ hx => cube_iff.mpr fun i => (cube_iff.mp hx i).trans (by linarith)
  have hi : cube N R ⊆ cube N (3*R) :=
    fun _ hx => cube_iff.mpr fun i => (cube_iff.mp hx i).trans (by linarith)
  have wi := (Slice.weight_cont N).continuousOn.integrableOn_compact (μ:=volume) (cube_compact N R)
  have mono := setIntegral_mono_set wi (ae_of_all _ (Slice.weight_nonneg N))
    (ae_of_all _ fun _ hx => lo hx)
  have z := gaussian_pos pn (by linarith : 1 ≤ 3*R) N
  have mass := (cube_mass big pn).trans
    (mul_le_mul_of_nonneg_left mono (by norm_num : (0:ℝ) ≤ 6))
  have pos : 0 < ∫ x in cube N R, Slice.weight N x := by linarith only [mass,z]
  obtain ⟨i,b⟩ := retained_moment pn hr N
  have cmp := setIntegral_mono_set i (ae_of_all _ fun x =>
    mul_nonneg (Slice.weight_nonneg N x) (exp_pos _).le) (ae_of_all _ fun _ hx => hi hx)
  refine normalised_reference (volume.restrict (cube N R)) (Slice.weight_cont N).measurable
    (Slice.weight_nonneg N) wi pos (envelope_measurable pn hr) (envelope_nonneg N R)
    (i.mono_set hi) ?_
  exact (cmp.trans b).trans (by linarith only [mass])

end Laws

section Core
variable {n : ℕ} {E : Fin n → Type} [∀ i, MeasurableSpace (E i)]

/-- The two numerical bounds from the compact reference laws. The slicing
    hypotheses include their own normalisation and full exponential moments. -/
theorem core_of_reference (μ : (i : Fin n) → Measure (E i))
    (F : (i : Fin n) → E i → ℂ) (Y : (i : Fin n) → E i → ℝ)
    (a : Fin n → ℝ) (u : ℝ) (Z : ((i : Fin n) → E i) → ℂ)
    (laws : ∀ i, Reference (μ i) (Y i))
    (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (small : ∀ i, 2*100001*u+a i ≤ 1/3)
    (hm : ∀ i, Measurable (F i)) (hf : ∀ i x, ‖F i x‖ ≤ u*Y i x)
    (hz : Measurable Z)
    (hr : ∀ x, 100001 * ‖Z x - ∑ i, centre (μ i) (F i) (x i)‖ ≤
      ∑ i, a i * (Y i (x i) + 180))
    (budget : (7*(∑ i, a i) + 18*(n:ℝ)*(2*100001*u)^2)*(exp 180 * 180) ≤ 1/2) :
    1999 ≤ 2000 * (∫ x, Complex.exp (Z x) ∂Measure.pi μ).re ∧
    (∫ x, ‖Complex.exp (Z x)‖ ∂Measure.pi μ) ≤ 2 := by
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => (laws i).prob
  exact of_slices μ F Y a 180 u Z (by norm_num) hu ha small hm
    (fun i => (laws i).measurable) (fun i => (laws i).nonneg)
    (fun i => (laws i).integrable) (fun i => (laws i).bound) hf hz hr budget

end Core
#print axioms core_of_reference

section Mixed
variable {n : ℕ} (D : Fin n → ℕ) (k : Fin n) (A : Set (Fin (D k) → ℝ)) (R : ℝ)

/-- The top rank is D k + 1. All other ranks are D i. -/
def coordinateLaw (i : Fin n) : Measure (Fin (D i) → ℝ) :=
  if h : i = k then h.symm ▸ topLaw A else blockLaw (D i) R

def coordinateEnvelope (i : Fin n) : (Fin (D i) → ℝ) → ℝ :=
  if i = k then topEnvelope (D i) R else envelope (D i) R

theorem coordinate_reference (big : 10^6 ≤ R)
    (inner : sectionBox (D k) (R/32) ⊆ A) (outer : A ⊆ sectionBox (D k) R)
    (pos : ∀ i, i ≠ k → 1 ≤ D i) (i : Fin n) :
    Reference (coordinateLaw D k A R i) (coordinateEnvelope D k R i) := by
  by_cases h : i = k
  · subst i
    simpa only [coordinateLaw, coordinateEnvelope, dif_pos rfl, if_pos rfl] using
      top_reference big inner outer
  · rw [coordinateLaw,coordinateEnvelope,dif_neg h,if_neg h]
    exact block_reference big (pos i h)

/-- Direct version with no reference-law or moment assumptions. Extend each
    slice and the residual by zero outside the compact integration sets,
    defining Z as the centred sum plus that residual. A non-product error
    such as the logarithm of the Jacobian correction enters through hr. -/
theorem core_from_blocks (big : 10^6 ≤ R)
    (inner : sectionBox (D k) (R/32) ⊆ A) (outer : A ⊆ sectionBox (D k) R)
    (pos : ∀ i, i ≠ k → 1 ≤ D i)
    (F : (i : Fin n) → (Fin (D i) → ℝ) → ℂ)
    (a : Fin n → ℝ) (u : ℝ) (Z : ((i : Fin n) → Fin (D i) → ℝ) → ℂ)
    (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (small : ∀ i, 2*100001*u+a i ≤ 1/3)
    (hm : ∀ i, Measurable (F i))
    (hf : ∀ i x, ‖F i x‖ ≤ u*coordinateEnvelope D k R i x)
    (hz : Measurable Z)
    (hr : ∀ x, 100001 * ‖Z x - ∑ i, centre (coordinateLaw D k A R i) (F i) (x i)‖ ≤
      ∑ i, a i * (coordinateEnvelope D k R i (x i) + 180))
    (budget : (7*(∑ i, a i) + 18*(n:ℝ)*(2*100001*u)^2)*(exp 180 * 180) ≤ 1/2) :
    1999 ≤ 2000 * (∫ x, Complex.exp (Z x) ∂Measure.pi (coordinateLaw D k A R)).re ∧
    (∫ x, ‖Complex.exp (Z x)‖ ∂Measure.pi (coordinateLaw D k A R)) ≤ 2 :=
  core_of_reference (coordinateLaw D k A R) F (coordinateEnvelope D k R) a u Z
    (coordinate_reference D k A R big inner outer pos) hu ha small hm hf hz hr budget

end Mixed

#print axioms coordinate_reference
#print axioms core_from_blocks

#print axioms normalised_formula
#print axioms normalised_reference
#print axioms top_reference
#print axioms block_reference
end OPAC038.Torus.Iterated.PhaseSum
