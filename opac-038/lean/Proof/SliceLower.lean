import SliceUpper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
Lower bound for the integral over the zero-trace cube. Both endpoints
of the comparison use the same compact normalizing constant.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Compact.Slice
open Powers
variable {d : ℕ} {R : ℝ}

theorem gauss_integral :
    Integrable (fun g : ℝ => exp (-(g^2)/2)) ∧
    (∫ g : ℝ, exp (-(g^2)/2)) = √(2*π) := by
  have h : (fun g : ℝ => exp (-(g^2)/2)) = fun g : ℝ => exp (-(1/2:ℝ)*g^2) := by
    funext g;congr 1;ring
  rw [h,integral_gaussian,show π/(1/2:ℝ)=2*π by ring]
  exact ⟨integrable_exp_neg_mul_sq (by norm_num), rfl⟩

theorem section_integrable (d : ℕ) (R : ℝ) :
    IntegrableOn (fun v => weight (d+1) (restorePair (0,v))) (sectionBox d R) :=
  ((weight_cont (d+1)).comp (section_cont d)).continuousOn.integrableOn_compact
    (section_compact d R)

theorem zero_slice_lower (big : 10^6 ≤ R) (d : ℕ) :
    (1 - exp (-((d+1:ℕ):ℝ))) * Z (gaussian (d+1) (3*R)) (d+1) ≤
      √(2*π) * ∫ v in sectionBox d (R/32), weight (d+1) (restorePair (0,v)) := by
  let B := sectionBox d (R/32)
  let D := cube (d+1) (R/64)
  let F := D.indicator (weight (d+1))
  let G := B.indicator (fun v => weight (d+1) (restorePair (0,v)))
  have dc : IsCompact D := cube_compact _ _
  have bc : IsCompact B := section_compact _ _
  have fi : Integrable F := ((weight_cont _).continuousOn.integrableOn_compact
    dc).integrable_indicator dc.measurableSet
  have hi : Integrable (F ∘ pairEquiv d) (volume.prod volume) :=
    ((pairEquiv_preserving d).integrable_comp_emb (pairEquiv d).measurableEmbedding).mpr fi
  have gi : Integrable G :=
    (section_integrable d (R/32)).integrable_indicator bc.measurableSet
  have cmp := integral_mono hi (gauss_integral.1.mul_prod gi)
  have ident : (∫ z, (F ∘ pairEquiv d) z ∂volume.prod volume) = ∫ x, F x :=
    (pairEquiv_preserving d).integral_comp' F
  rw [ident,integral_prod_mul (fun g : ℝ => exp (-(g^2)/2)) G,gauss_integral.2] at cmp
  apply (small_cube (d:=d) big le_rfl).trans
  rw [← integral_indicator dc.measurableSet, ← integral_indicator bc.measurableSet]
  apply cmp
  rintro ⟨g,v⟩
  change D.indicator (weight (d+1)) (restorePair (g,v)) ≤ exp (-(g^2)/2) * G v
  by_cases a : restorePair (g,v) ∈ D
  · have b : v ∈ B := cube_iff.mpr (restore_inner (cube_iff.mp a))
    unfold G
    rw [Set.indicator_of_mem a,Set.indicator_of_mem b,weight_restore_full,mul_comm]
  · rw [Set.indicator_of_not_mem a]
    exact mul_nonneg (exp_pos _).le (Set.indicator_nonneg (fun _ _ => weight_nonneg _ _) _)

theorem zero_slice_control (big : 10^6 ≤ R) {A : Set (Fin d → ℝ)}
    (inner : sectionBox d (R/32) ⊆ A) (outer : A ⊆ sectionBox d R) :
    let W := fun v : Fin d → ℝ => weight (d+1) (restorePair (0,v))
    let Y := fun v : Fin d → ℝ => moment (d+1) (d+1) R (restorePair (0,v))
    let Z₀ := Z (gaussian (d+1) (3*R)) (d+1)
    0 < (∫ v in A, W v) ∧
      Z₀ ≤ 6 * (∫ v in A, W v) ∧
      IntegrableOn (fun v => W v * Y v) A ∧
      (∫ v in A, W v * Y v) ≤ 180 * (∫ v in A, W v) := by
  intro W Y Z₀
  have hr : 1 ≤ R := by linarith
  have p : 1 ≤ d+1 := Nat.succ_pos _
  have q : (1:ℝ) ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast p
  have z : 0 < Z₀ := gaussian_pos p (by linarith) _
  have h : exp (-((d+1:ℕ):ℝ)) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [q,Real.add_one_le_exp ((d+1:ℕ):ℝ)])
  have sq : √(2*π) ≤ 3 := by
    rw [sqrt_le_left (by norm_num)]
    linarith only [Real.pi_le_four]
  have w (v) : 0 ≤ W v := weight_nonneg _ _
  have i : IntegrableOn W A := (section_integrable d R).mono_set outer
  have m : (∫ v in sectionBox d (R/32), W v) ≤ ∫ v in A, W v :=
    setIntegral_mono_set i (ae_of_all _ w) (ae_of_all _ fun _ hx => inner hx)
  have a := (zero_slice_lower big d).trans (mul_le_mul sq m (integral_nonneg w) (by norm_num))
  have b : Z₀ ≤ 6 * ∫ v in A, W v := by
    change (1 - exp (-((d+1:ℕ):ℝ))) * Z₀ ≤ 3 * (∫ v in A, W v) at a
    linarith only [a,mul_le_mul_of_nonneg_right h z.le]
  have j : IntegrableOn (fun v => W v * Y v) (sectionBox d R) :=
    (((weight_cont _).comp (section_cont d)).mul
      ((moment_cont p hr d).comp (section_cont d))).continuousOn.integrableOn_compact
        (section_compact d R)
  refine ⟨by linarith only [z,b],b,j.mono_set outer,?_⟩
  have t := setIntegral_mono_set j (ae_of_all _ fun v => mul_nonneg (w v) (exp_pos _).le)
    (ae_of_all _ fun _ hx => outer hx)
  have u : (∫ v in A, W v * Y v) ≤ 30 * Z₀ := t.trans (zero_slice_upper hr d)
  linarith only [b,u]

end OPAC038.Compact.Slice
