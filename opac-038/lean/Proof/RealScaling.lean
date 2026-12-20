import StageJoint
import Assembly

/-!
# Positive diagonal changes of variables on the full central chart
Every frequency and Jacobian remains inside the actual density. This
identifies the exact volume factor before matching the density to the
weighted product of compact ensembles.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real
namespace OPAC038.Torus.Iterated.Stage.Volume
open Clipped ClippedProduct WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {d j : ℕ}

def stretch (s : R d) : R d →ₗ[ℝ] R d where
  toFun x k := s k * x k
  map_add' x y := by funext k; simp [mul_add]
  map_smul' c x := by funext k; simp [mul_left_comm]

theorem stretch_det (s : R d) : LinearMap.det (stretch s) = ∏ k, s k := by
  rw [← LinearMap.det_toMatrix']
  have h : LinearMap.toMatrix' (stretch s) = Matrix.diagonal s := by
    ext i j
    simp only [LinearMap.toMatrix'_apply,stretch,LinearMap.coe_mk,AddHom.coe_mk]
    by_cases e : i = j
    · subst j; simp
    · simp [Matrix.diagonal_apply,e,Ne.symm e]
  rw [h,Matrix.det_diagonal]

theorem stretch_emb {s : R d} (hs : ∀ k, 0 < s k) : MeasurableEmbedding (stretch s) := by
  let e : R d ≃ᵐ R d := {
    toFun := stretch s
    invFun := stretch (fun k => (s k)⁻¹)
    left_inv := by
      intro x
      funext k
      exact inv_mul_cancel_left₀ (hs k).ne' _
    right_inv := by
      intro x
      funext k
      exact mul_inv_cancel_left₀ (hs k).ne' _
    measurable_toFun := (stretch _).continuous_of_finiteDimensional.measurable
    measurable_invFun := (stretch _).continuous_of_finiteDimensional.measurable }
  exact e.measurableEmbedding

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem stretch_integral (s : R d) (hs : ∀ k, 0 < s k)
    {A : Set (R d)} (mA : MeasurableSet A) (F : R d → G) :
    (∫ y in A, F y) = (∏ k, s k) • ∫ x in (stretch s ⁻¹' A), F (stretch s x) := by
  have hd : 0 < ∏ k, s k := prod_pos (fun k _ => hs k)
  have ne : LinearMap.det (stretch s) ≠ 0 := by rw [stretch_det];exact hd.ne'
  have hm := (stretch_emb hs).measurable
  rw [← (stretch_emb hs).integral_map F, ← Measure.restrict_map hm mA,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume ne,stretch_det,
    abs_of_pos (inv_pos.mpr hd), Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr hd).le,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]

theorem scaled_joint (a : Input (d+1) j) (w : Fin j → ℝ) (hw : ∀ k, w k ≤ 1/2)
    (t : ℝ) (s : R j) (ht : 0 < t) (hs : ∀ k, 0 < s k)
    {F : T (d+1) × T j → G} (h : Integrable F) :
    (∫ z in a.core w, F z) =
      (((d:ℝ)+1) * (∏ i, s i) * t^d) •
      ∫ Y in stretch s ⁻¹' laterDomain w,
        ∫ x in stretch (fun _ => t) ⁻¹' topDomain a, ∫ b : UnitAddCircle,
          F (centred (stretch (fun _ => t) x) b,turns (stretch s Y)) := by
  rw [joint_integral a w hw h, stretch_integral s hs (later_measurable w)]
  simp_rw [stretch_integral (fun _ => t) (fun _ => ht) (top_measurable a)]
  rw [integral_smul,smul_smul,smul_smul]
  simp [mul_assoc]

/-- Applies the volume theorem to both integrands at a fitted sample.
    Both identities are valid before selecting the compact product law. -/
theorem fitted_joint (a : Shift.Sample) (f : ℕ → ℕ) (D : Input (d+1) j)
    (eq : rank a.row = d+1+j)
    (w : Fin j → ℝ) (hw : ∀ k, w k ≤ 1/2)
    (t : ℝ) (s : R j) (ht : 0 < t) (hs : ∀ k, 0 < s k) :
    let F := Fitted.rawF a f D eq
    let m := ((d:ℝ)+1) * (∏ i, s i) * t^d
    let E := fun (Y : R j) (x : R d) (b : UnitAddCircle) =>
      F (centred (stretch (fun _ => t) x) b,turns (stretch s Y))
    let V := stretch s ⁻¹' laterDomain w
    let A := stretch (fun _ => t) ⁻¹' topDomain D
    (∫ z in D.core w, F z) = m • (∫ Y in V, ∫ x in A, ∫ b, E Y x b) ∧
    (∫ z in D.core w, ‖F z‖) = m • (∫ Y in V, ∫ x in A, ∫ b, ‖E Y x b‖) := by
  have h := (moments_AB a.n f a.row a.ks (D.contour eq) a.len a.same).1
  exact ⟨scaled_joint D w hw t s ht hs h, scaled_joint D w hw t s ht hs h.norm⟩

#print axioms stretch_det
#print axioms stretch_integral
#print axioms scaled_joint
#print axioms fitted_joint
end OPAC038.Torus.Iterated.Stage.Volume
