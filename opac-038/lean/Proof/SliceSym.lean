import CompactLocal

/-!
# Reflection of the compact Gaussian Vandermonde law

The simultaneous negation of all coordinates preserves the Gaussian
base, the box and the squared discriminant. In particular the trace is
centred, with the same conclusion after restricting to a symmetric set.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Real Finset
namespace OPAC038.Compact.Powers
open Ensemble

theorem invariant_weight {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {σ : E → E} (mp : MeasurePreserving σ ν ν) (emb : MeasurableEmbedding σ)
    (w : E → ENNReal) (sym : ∀ x, w (σ x) = w x) :
    MeasurePreserving σ (ν.withDensity w) (ν.withDensity w) := by
  refine ⟨mp.measurable,?_⟩
  ext A hA
  rw [Measure.map_apply mp.measurable hA,withDensity_apply _ (mp.measurable hA),
    withDensity_apply _ hA]
  simpa only [sym] using mp.setLIntegral_comp_preimage_emb emb w A

theorem invariant_restrict {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {σ : E → E} (mp : MeasurePreserving σ ν ν) (emb : MeasurableEmbedding σ)
    (A : Set E) (sym : σ ⁻¹' A = A) :
    MeasurePreserving σ (ν.restrict A) (ν.restrict A) := by
  refine ⟨mp.measurable,?_⟩
  have h := emb.restrict_map ν A
  rw [mp.map_eq,sym] at h
  exact h.symm

theorem gaussian_reflection (N : ℕ) (D : ℝ) :
    MeasurePreserving (fun x : ℝ => -x) (gaussian N D) (gaussian N D) := by
  have e : (fun x : ℝ => -x) ⁻¹' Set.Icc (-D) D = Set.Icc (-D) D := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Icc]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  have emb : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have p := invariant_restrict (Measure.measurePreserving_neg (volume : Measure ℝ)) emb _ e
  unfold gaussian
  apply invariant_weight p emb
  intro x
  simp only [neg_sq]

theorem product_reflection (N d : ℕ) (D : ℝ) :
    MeasurePreserving (fun x : Fin d → ℝ => -x)
      (pm (gaussian N D) d) (pm (gaussian N D) d) := by
  exact measurePreserving_pi (α:=fun _ : Fin d => ℝ) (β:=fun _ : Fin d => ℝ)
    (fun _ => gaussian N D) (fun _ => gaussian N D)
    (f:=fun _ x => -x) (fun _ => gaussian_reflection N D)

theorem delta_reflection {d : ℕ} (x : Fin d → ℝ) : delta (-x)^2 = delta x^2 := by
  simp only [delta,Pi.neg_apply,← Finset.prod_pow]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  ring

theorem law_reflection (N d : ℕ) (D : ℝ) :
    MeasurePreserving (fun x : Fin d → ℝ => -x)
      (law (gaussian N D) d) (law (gaussian N D) d) := by
  unfold law
  apply invariant_weight (product_reflection N d D) (Homeomorph.neg _).measurableEmbedding
  intro x
  rw [delta_reflection]

theorem reference_reflection (N d : ℕ) (R : ℝ) :
    MeasurePreserving (fun x : Fin (d+1) → ℝ => -x)
      (referenceLaw N d R) (referenceLaw N d R) :=
  law_reflection N (d+1) (3*R)

theorem trace_center {N : ℕ} {D : ℝ} (_pn : 1 ≤ N) (_hd : 1 ≤ D) (d : ℕ) :
    average (gaussian N D) d (fun x => x) = 0 := by
  let F := fun x : Fin d → ℝ => S (fun y => y) x * delta x ^ 2
  have h := (product_reflection N d D).integral_comp
    (Homeomorph.neg (Fin d → ℝ)).measurableEmbedding F
  have e (x : Fin d → ℝ) : F (-x) = -F x := by
    simp only [F,delta_reflection,S,Pi.neg_apply,Finset.sum_neg_distrib,neg_mul]
  simp_rw [e,integral_neg] at h
  have z : (∫ x, F x ∂pm (gaussian N D) d) = 0 := by linarith
  rw [average,show (∫ x, S (fun y => y) x * delta x ^ 2 ∂pm (gaussian N D) d) = 0 from z,zero_div]

theorem trace_zero (N d : ℕ) (R : ℝ) :
    (∫ x, ∑ i, x i ∂referenceLaw N d R) = 0 := by
  have h := (reference_reflection N d R).integral_comp
    (Homeomorph.neg (Fin (d+1) → ℝ)).measurableEmbedding (fun x => ∑ i, x i)
  simp only [Pi.neg_apply,Finset.sum_neg_distrib,integral_neg] at h
  linarith

/-- Integrability makes the zero trace identity an expectation, even
    before imposing a central trace slice. -/
theorem trace_integrable {N : ℕ} {D : ℝ} (pn : 1 ≤ N) (hd : 1 ≤ D) (d : ℕ) :
    Integrable (fun x => ∑ i, x i) (law (gaussian N D) (d+1)) := by
  apply law_integrable (gaussian_pos pn hd (d+1))
  obtain ⟨B,_⟩ := density (gaussian_ne_zero pn hd) (by linarith : 0 ≤ D) (gaussian_support N D) d
  exact ExpTilt.box_integrable B ((delta_cont.pow 2).mul
    (continuous_finset_sum _ fun i _ => continuous_apply i))

theorem reference_trace {N d : ℕ} {R : ℝ} (big : 10^6 ≤ R) (dn : d+1 ≤ N) :
    Integrable (fun x => ∑ i, x i) (referenceLaw N d R) ∧
    (∫ x, ∑ i, x i ∂referenceLaw N d R) = 0 :=
  ⟨trace_integrable (by omega : 1 ≤ N) (by linarith : 1 ≤ 3*R) d,trace_zero N d R⟩

theorem trace_slice_reflection (N d : ℕ) (R b : ℝ) :
    let ν := (referenceLaw N d R).restrict {x | |∑ i, x i| ≤ b}
    MeasurePreserving (fun x : Fin (d+1) → ℝ => -x) ν ν := by
  intro ν
  apply invariant_restrict (reference_reflection N d R) (Homeomorph.neg _).measurableEmbedding
  ext x
  simp only [Set.mem_preimage,Set.mem_setOf_eq,Pi.neg_apply,Finset.sum_neg_distrib,abs_neg]

end OPAC038.Compact.Powers

