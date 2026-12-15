import CompactLocal

/-!
The compact Gaussian product reference measure as a density on an
ordinary Lebesgue cube. This permits real changes of variables for
the trace constraint, including non-product tests.
-/
noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Compact.Slice
open Powers Ensemble

def cube (p : ℕ) (D : ℝ) := Set.univ.pi fun _ : Fin p => Set.Icc (-D) D
def radial (N : ℕ) {p : ℕ} (x : Fin p → ℝ) :=
  exp (-(N:ℝ)*(∑ i, (x i)^2)/2)

theorem cube_compact (p : ℕ) (D : ℝ) : IsCompact (cube p D) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem cube_iff {p : ℕ} {D : ℝ} {x : Fin p → ℝ} :
    x ∈ cube p D ↔ ∀ i, |x i| ≤ D :=
  ⟨fun h i => abs_le.mpr (h i (Set.mem_univ _)),fun h i _ => abs_le.mp (h i)⟩

theorem radial_cont (N p : ℕ) : Continuous (radial (p:=p) N) :=
  ((continuous_const.mul (continuous_finset_sum _ fun i _ =>
    (continuous_apply i).pow 2)).div_const _).rexp

theorem radial_prod (N : ℕ) {p : ℕ} (x : Fin p → ℝ) :
    radial N x = ∏ i, exp (-(N:ℝ)*(x i)^2/2) := by
  rw [radial,Finset.mul_sum,Finset.sum_div,Real.exp_sum]

theorem pi_gaussian (N p : ℕ) (D : ℝ) :
    pm (gaussian N D) p =
      (volume.restrict (cube p D)).withDensity (fun x => ENNReal.ofReal (radial N x)) := by
  apply Measure.pi_eq
  intro s hs
  let J := Set.Icc (-D) D
  let B := fun i => s i ∩ J
  have bm : ∀ i, MeasurableSet (B i) := fun i => (hs i).inter measurableSet_Icc
  have eq : Set.univ.pi s ∩ cube p D = Set.univ.pi B := by
    ext x
    exact ⟨fun h i hi => ⟨h.1 i hi,h.2 i hi⟩,fun h =>
      ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩⟩
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_restrict
    (MeasurableSet.univ_pi hs),eq]
  have it : IntegrableOn (radial N) (Set.univ.pi B) := by
    exact ((radial_cont N p).continuousOn.integrableOn_compact (cube_compact p D)).mono_set
      (fun _ hx i hi => (hx i hi).2)
  rw [← ofReal_integral_eq_lintegral_ofReal it (ae_of_all _ (fun _ => (exp_pos _).le))]
  let f (i : Fin p) (t : ℝ) := (B i).indicator (fun a : ℝ => exp (-(N:ℝ)*a^2/2)) t
  have id (x : Fin p → ℝ) :
      (Set.univ.pi B).indicator (radial N) x = ∏ i, f i (x i) := by
    by_cases a : x ∈ Set.univ.pi B
    · rw [Set.indicator_of_mem a,radial_prod]
      exact prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (a i (Set.mem_univ _)) (fun t : ℝ => exp (-(N:ℝ)*t^2/2))).symm
    · rw [Set.indicator_of_not_mem a]
      simp only [Set.mem_pi,Set.mem_univ,forall_true_left] at a
      obtain ⟨i,hi⟩ := not_forall.mp a
      symm
      exact prod_eq_zero (mem_univ i) (Set.indicator_of_not_mem hi
        (fun t : ℝ => exp (-(N:ℝ)*t^2/2)))
  have sc (i : Fin p) : (∫ t, f i t) = ∫ t in B i, exp (-(N:ℝ)*t^2/2) :=
    integral_indicator (bm i)
  have nn (i : Fin p) : 0 ≤ ∫ t, f i t := by
    rw [sc]
    exact integral_nonneg fun _ => (exp_pos _).le
  rw [← integral_indicator (MeasurableSet.univ_pi bm)]
  simp_rw [id]
  rw [integral_fintype_prod_eq_prod (Fin p) f,ENNReal.ofReal_prod_of_nonneg (fun i _ => nn i)]
  apply prod_congr rfl
  intro i _
  have hi : IntegrableOn (fun a : ℝ => exp (-(N:ℝ)*a^2/2)) (B i) :=
    ((gaussian_cont N).continuousOn.integrableOn_compact (isCompact_Icc (a:=-D) (b:=D))).mono_set
      Set.inter_subset_right
  rw [sc,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => (exp_pos _).le)),
    gaussian,withDensity_apply _ (hs i),Measure.restrict_restrict (hs i)]

theorem integral_pm_gaussian (N p : ℕ) (D : ℝ) (F : (Fin p → ℝ) → ℝ) :
    (∫ x, F x ∂pm (gaussian N D) p) = ∫ x in cube p D, radial N x * F x := by
  rw [pi_gaussian,integral_withDensity_eq_integral_toReal_smul
    (radial_cont N p).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [radial, ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

end OPAC038.Compact.Slice
