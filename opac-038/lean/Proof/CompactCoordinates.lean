import CompactPowers

/-!
Permutation symmetry of the compact ensemble and the full box tail.
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Finset
namespace OPAC038.Compact.Powers
open Ensemble
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {d n : ℕ}

theorem delta_swap (i j : Fin n) (x : Fin n → ℝ) :
    delta (x ∘ Equiv.swap i j) ^ 2 = delta x ^ 2 := by
  by_cases h : i = j
  · subst j
    simp
  let σ := Equiv.swap i j
  have e : powerMatrix (x ∘ Equiv.swap i j) = (powerMatrix x).submatrix σ id := rfl
  rw [← power_det,← power_det,e,Matrix.det_permute]
  simp [σ,Equiv.Perm.sign_swap h]

theorem same_tail (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) (i j : Fin n) :
    (∫ x in {x : Fin n → ℝ | a ≤ |x i|}, delta x ^ 2 ∂pm μ n) =
    (∫ x in {x : Fin n → ℝ | a ≤ |x j|}, delta x ^ 2 ∂pm μ n) := by
  let σ := Equiv.swap i j
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ
  have mp : MeasurePreserving e (pm μ n) (pm μ n) :=
    measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ
  have eq (x : Fin n → ℝ) : e x = x ∘ σ := by
    funext k
    have b := MeasurableEquiv.piCongrLeft_apply_apply σ (β:=fun _ => ℝ) x (σ k)
    change e x (σ (σ k)) = x (σ k) at b
    simpa [σ] using b
  have sub : e ⁻¹' {x | a ≤ |x j|} = {x | a ≤ |x i|} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_setOf_eq,eq,Function.comp_apply,σ,Equiv.swap_apply_right]
  have r := mp.setIntegral_preimage_emb e.measurableEmbedding
    (fun x => delta x ^ 2) {x | a ≤ |x j|}
  rw [sub] at r
  simp_rw [eq,σ,delta_swap] at r
  exact r

def escaped (r : ℕ) (a : ℝ) := {x : Fin r → ℝ | ∃ i, a ≤ |x i|}

theorem all_tail (a : ℝ) (hi : Integrable (fun x => delta x ^ 2) (pm μ (n+1))) :
    (∫ x in escaped (n+1) a, delta x ^ 2 ∂pm μ (n+1)) ≤
      (↑(n+1):ℝ) * (∫ x in {x : Fin (n+1) → ℝ | a ≤ |x 0|}, delta x ^ 2 ∂pm μ (n+1)) := by
  let A (i : Fin (n+1)) := {x : Fin (n+1) → ℝ | a ≤ |x i|}
  have ma (i) : MeasurableSet (A i) :=
    (isClosed_le continuous_const (continuous_apply i).abs).measurableSet
  have me : MeasurableSet (escaped (n+1) a) := by
    rw [show escaped (n+1) a = ⋃ i, A i by ext x;simp [escaped,A]]
    exact MeasurableSet.iUnion ma
  let f := fun x : Fin (n+1) → ℝ => delta x ^ 2
  have pos : ∀ i x, 0 ≤ (A i).indicator f x := fun _ _ =>
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have test (x) : (escaped (n+1) a).indicator f x ≤ ∑ i, (A i).indicator f x := by
    by_cases b : x ∈ escaped (n+1) a
    · rw [Set.indicator_of_mem b]
      obtain ⟨i,hx⟩ := b
      have v := single_le_sum (f:=fun j => (A j).indicator f x) (fun j _ => pos j x) (mem_univ i)
      simpa only [Set.indicator_of_mem (show x ∈ A i from hx)] using v
    · rw [Set.indicator_of_not_mem b]
      exact sum_nonneg fun _ _ => pos _ _
  have int (i) (_ : i ∈ Finset.univ) : Integrable ((A i).indicator f) (pm μ (n+1)) :=
    hi.indicator (ma i)
  have b := integral_mono (hi.indicator me) (integrable_finset_sum _ int) test
  rw [integral_indicator me,integral_finset_sum _ int] at b
  apply b.trans
  have e (i) : (∫ x, (A i).indicator f x ∂pm μ (n+1)) = ∫ x in A 0, f x ∂pm μ (n+1) := by
    rw [integral_indicator (ma i)]
    exact same_tail μ a i 0
  simp_rw [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

end OPAC038.Compact.Powers
