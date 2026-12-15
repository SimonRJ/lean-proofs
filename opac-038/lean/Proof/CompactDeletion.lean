import CompactPowers
import CompactInsertion

/-!
# Deletion for compact Gaussian Vandermonde ensembles

The Gaussian parameter stays fixed as coordinates are removed. The bound
is uniform in both the remaining coordinates and the box radius D ≥ 1.
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure Finset Real Filter
namespace OPAC038.Compact.Powers
open Ensemble
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {N d : ℕ} {D : ℝ}

/-- The reference measure on one coordinate, without an extra normaliser. -/
def gaussian (N : ℕ) (D : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (-D) D)).withDensity
    (fun t : ℝ => ENNReal.ofReal (exp (-(N:ℝ)*t^2/2)))

theorem gaussian_cont (N : ℕ) : Continuous (fun t : ℝ => exp (-(N:ℝ)*t^2/2)) :=
  ((continuous_const.mul (continuous_id'.pow _)).div_const _).rexp

instance gaussian_finite (N : ℕ) (D : ℝ) : IsFiniteMeasure (gaussian N D) := by
  have hi : IntegrableOn (fun t : ℝ => exp (-(N:ℝ)*t^2/2)) (Set.Icc (-D) D) :=
    (gaussian_cont N).continuousOn.integrableOn_compact isCompact_Icc
  exact isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral

instance gaussian_atomless (N : ℕ) (D : ℝ) : NoAtoms (gaussian N D) where
  measure_singleton t := by
    unfold gaussian
    exact withDensity_absolutelyContinuous _ _ (measure_singleton t)

theorem gaussian_support (N : ℕ) (D : ℝ) : ∀ᵐ t ∂gaussian N D, |t| ≤ D := by
  have b : ∀ᵐ t ∂volume.restrict (Set.Icc (-D) D), |t| ≤ D :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ ht => abs_le.mpr ht
  exact (withDensity_absolutelyContinuous _ _).ae_le b

theorem gaussian_integral (N : ℕ) (D : ℝ) (F : ℝ → ℝ) :
    (∫ t, F t ∂gaussian N D) =
      ∫ t in Set.Icc (-D) D, exp (-(N:ℝ)*t^2/2)*F t := by
  unfold gaussian
  rw [integral_withDensity_eq_integral_toReal_smul (gaussian_cont N).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]

theorem box_mass_integrable (hs : ∀ᵐ x ∂μ, |x| ≤ D) (d : ℕ) :
    Integrable (fun x : Fin d → ℝ => delta x ^ 2) (pm μ d) := by
  let K := Set.pi Set.univ (fun _ : Fin d => Set.Icc (-D) D)
  have compact : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have h (i : Fin d) : ∀ᵐ x ∂pm μ d, |x i| ≤ D :=
    (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin d => μ) (i:=i)).eventually hs
  have a : ∀ᵐ x ∂pm μ d, x ∈ K := by
    filter_upwards [eventually_all.mpr h] with x hx
    exact fun i _ => abs_le.mp (hx i)
  unfold pm at *
  have b := ((delta_cont (r:=d)).pow 2).continuousOn.integrableOn_compact
    (μ:=Measure.pi fun _ : Fin d => μ) compact
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem a] at b
  exact b

theorem delta_insert (t : ℝ) (y : Fin d → ℝ) :
    delta (Fin.cons t y : Fin (d+1) → ℝ)^2 = (∏ i, (t-y i))^2 * delta y ^ 2 := by
  have h : delta (Fin.cons t y : Fin (d+1) → ℝ) = (∏ i, (y i-t))*delta y := by
    simp [delta,Fin.prod_univ_succ]
  rw [h,mul_pow,← Finset.prod_pow,← Finset.prod_pow]
  congr 1
  apply prod_congr rfl
  intro i _
  ring

theorem Z_zero (μ : Measure ℝ) [IsFiniteMeasure μ] : Z μ 0 = 1 := by
  simp [Z,delta,pm,measureReal_def]

/-- Split off the first coordinate by the product-measure isomorphism.
    The statement includes integrability of the right-hand side. -/
theorem insert_identity (hs : ∀ᵐ x ∂μ, |x| ≤ D) (d : ℕ) :
    let F := fun y : Fin d → ℝ => (∫ t, (∏ i, (t-y i))^2 ∂μ) * delta y ^ 2
    Integrable F (pm μ d) ∧ Z μ (d+1) = ∫ y, F y ∂pm μ d := by
  intro F
  letI : IsFiniteMeasure (pm μ d) := by unfold pm;infer_instance
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm
  have pres : MeasurePreserving e (μ.prod (pm μ d)) (pm μ (d+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => μ) 0).symm
  let G := fun z : ℝ × (Fin d → ℝ) => delta (e z) ^ 2
  have gi : Integrable G (μ.prod (pm μ d)) :=
    (pres.integrable_comp_emb e.measurableEmbedding).mpr (box_mass_integrable hs (d+1))
  have eq : F = fun y => ∫ t, G (t,y) ∂μ := by
    funext y
    unfold F G
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]
    exact (delta_insert t y).symm
  rw [eq,Z]
  refine ⟨gi.integral_prod_right,?_⟩
  rw [← integral_prod_symm G gi]
  exact (pres.integral_comp' (fun x => delta x ^ 2)).symm

theorem insert_lower (hs : ∀ᵐ x ∂μ, |x| ≤ D) {c : ℝ}
    (lower : ∀ y : Fin d → ℝ, c ≤ ∫ t, (∏ i, (t-y i))^2 ∂μ) :
    c * Z μ d ≤ Z μ (d+1) := by
  obtain ⟨int,eq⟩ := insert_identity hs d
  rw [eq,Z,← integral_const_mul]
  exact integral_mono ((box_mass_integrable hs d).const_mul c) int
    (fun y => mul_le_mul_of_nonneg_right (lower y) (sq_nonneg _))

theorem coordinate_lower (pn : 1 ≤ N) (hd : 1 ≤ D) (dn : d ≤ N) (y : Fin d → ℝ) :
    exp (-5*(N:ℝ)) ≤ ∫ t, (∏ i, (t-y i))^2 ∂gaussian N D := by
  rw [gaussian_integral]
  have cf : Continuous (fun t : ℝ => exp (-(N:ℝ)*t^2/2)*(∏ i, (t-y i))^2) :=
    (gaussian_cont N).mul ((continuous_finset_prod _ (fun _ _ =>
      continuous_id'.sub continuous_const)).pow _)
  apply (Insertion.weighted pn dn y).trans
  apply setIntegral_mono_set cf.integrableOn_Icc (ae_of_all _ (fun _ => by positivity))
  exact ae_of_all _ (fun _ h => ⟨(neg_le_neg hd).trans h.1,h.2.trans hd⟩)

theorem gaussian_ne_zero (pn : 1 ≤ N) (hd : 1 ≤ D) : gaussian N D ≠ 0 := by
  have b : exp (-5*(N:ℝ)) ≤ ∫ t, (∏ i : Fin 0, (t-(0:Fin 0 → ℝ) i))^2 ∂gaussian N D := by
    exact coordinate_lower pn hd (Nat.zero_le N) 0
  intro h
  rw [h,integral_zero_measure] at b
  exact (not_le_of_gt (exp_pos _)) b

theorem gaussian_pos (pn : 1 ≤ N) (hd : 1 ≤ D) (d : ℕ) :
    0 < Z (gaussian N D) d := by
  cases d with
  | zero => rw [Z_zero];exact zero_lt_one
  | succ d => exact mass_pos (gaussian_ne_zero pn hd) (zero_le_one.trans hd) (gaussian_support _ _) d

theorem deletion (pn : 1 ≤ N) (hd : 1 ≤ D) (dn : d ≤ N) :
    exp (-5*(N:ℝ))*Z (gaussian N D) d ≤ Z (gaussian N D) (d+1) :=
  insert_lower (gaussian_support _ _) (coordinate_lower pn hd dn)

theorem deletion_many {m : ℕ} (pn : 1 ≤ N) (hd : 1 ≤ D) (dm : d+m ≤ N) :
    exp (-5*(N:ℝ)*m)*Z (gaussian N D) d ≤ Z (gaussian N D) (d+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,mul_add,mul_one,add_comm (_ * _ * (m:ℝ)),exp_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le).trans
      (deletion pn hd (by omega : d+m ≤ N))

theorem deletion_ratio {m : ℕ} (pn : 1 ≤ N) (hd : 1 ≤ D) (dm : d+m ≤ N) :
    Z (gaussian N D) d / Z (gaussian N D) (d+m) ≤ exp (5*(N:ℝ)*m) := by
  rw [div_le_iff₀ (gaussian_pos pn hd _),← div_le_iff₀' (exp_pos _),div_eq_inv_mul,← exp_neg,
    ← neg_mul,← neg_mul]
  exact deletion_many pn hd dm

theorem gaussian_floor (pn : 1 ≤ N) (hd : 1 ≤ D) :
    exp (-5*(N:ℝ)^2) ≤ Z (gaussian N D) N := by
  simpa only [Z_zero,mul_one,zero_add,← mul_assoc,sq] using
    (deletion_many (d:=0) (m:=N) pn hd (by simp))

/-- Fubini with an arbitrary measurable restriction on the inserted coordinate. -/
theorem insert_event (hs : ∀ᵐ x ∂μ, |x| ≤ D) (d : ℕ) {E : Set ℝ} (he : MeasurableSet E) :
    let F := fun y : Fin d → ℝ => (∫ t in E, (∏ i, (t-y i))^2 ∂μ) * delta y ^ 2
    Integrable F (pm μ d) ∧
      (∫ x in {x : Fin (d+1) → ℝ | x 0 ∈ E}, delta x ^ 2 ∂pm μ (d+1)) =
      ∫ y, F y ∂pm μ d := by
  intro F
  letI : IsFiniteMeasure (pm μ d) := by unfold pm;infer_instance
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm
  have pres : MeasurePreserving e (μ.prod (pm μ d)) (pm μ (d+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => μ) 0).symm
  let A := {x : Fin (d+1) → ℝ | x 0 ∈ E}
  have ma : MeasurableSet A := he.preimage (measurable_pi_apply _)
  let W := A.indicator (fun x => delta x ^2)
  let G := W ∘ e
  have gi : Integrable G (μ.prod (pm μ d)) :=
    (pres.integrable_comp_emb e.measurableEmbedding).mpr ((box_mass_integrable hs (d+1)).indicator ma)
  have eq : F = fun y => ∫ t, G (t,y) ∂μ := by
    funext y
    unfold F
    rw [← integral_mul_const,← integral_indicator he]
    apply integral_congr_ae
    filter_upwards with t
    simp only [G,W,A,Function.comp_apply,Set.indicator,Set.mem_setOf_eq,e,
      MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
      Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq,Fin.cons_zero,delta_insert]
    rfl
  rw [eq,← integral_indicator ma]
  refine ⟨gi.integral_prod_right,?_⟩
  rw [← integral_prod_symm G gi]
  exact (pres.integral_comp' W).symm

theorem coordinate_tail (N : ℕ) {a : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ a)
    (y : Fin d → ℝ) (hy : ∀ i, |y i| ≤ D) :
    (∫ t in {t : ℝ | a ≤ |t|}, (∏ i, (t-y i))^2 ∂gaussian N D) ≤
      (2*D)^(2*d)*(2*D)*exp (-(N:ℝ)*a^2/2) := by
  let E := {t : ℝ | a ≤ |t|}
  have me : MeasurableSet E := (isClosed_le continuous_const continuous_id'.abs).measurableSet
  let g := fun t => (∏ i, (t-y i))^2
  have cg : Continuous g := (continuous_finset_prod _ (fun _ _ =>
    continuous_id'.sub continuous_const)).pow _
  let B := (2*D)^(2*d)*exp (-(N:ℝ)*a^2/2)
  have hi : IntegrableOn (fun t => exp (-(N:ℝ)*t^2/2)*E.indicator g t) (Set.Icc (-D) D) := by
    simp_rw [← Set.indicator_mul_right E (fun t => exp (-(N:ℝ)*t^2/2)) g]
    exact ((gaussian_cont N).mul cg).integrableOn_Icc.indicator me
  rw [← integral_indicator me,gaussian_integral]
  apply le_trans (b:=∫ _t in Set.Icc (-D) D, B)
  · apply setIntegral_mono_on hi continuous_const.integrableOn_Icc measurableSet_Icc
    intro t ht
    by_cases e : t ∈ E
    · rw [Set.indicator_of_mem e]
      have b : g t ≤ (2*D)^(2*d) := by
        have p (i : Fin d) (_ : i ∈ Finset.univ) : (t-y i)^2 ≤ (2*D)^2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by
            linarith only [abs_le.mpr ht,hy i])) _
        unfold g
        rw [← Finset.prod_pow]
        apply (prod_le_prod (fun _ _ => sq_nonneg _) p).trans
        rw [prod_const,card_univ,Fintype.card_fin,pow_mul]
      have k : a^2 ≤ t^2 := (pow_le_pow_left₀ ha (show a ≤ |t| from e) 2).trans (sq_abs t).le
      unfold B
      rw [mul_comm]
      have v : -(N:ℝ)*t^2/2 ≤ -(N:ℝ)*a^2/2 := by
        linarith only [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α:=ℝ) N)]
      exact mul_le_mul b (exp_le_exp.mpr v) (exp_pos _).le (by positivity)
    · rw [Set.indicator_of_not_mem e,mul_zero]
      unfold B
      positivity
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith : -D ≤ D)]
    unfold B
    exact le_of_eq (by ring)

theorem first_tail {a : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ a) :
    (∫ x in {x : Fin (d+1) → ℝ | a ≤ |x 0|}, delta x ^ 2 ∂pm (gaussian N D) (d+1)) ≤
      (2*D)^(2*d)*(2*D)*exp (-(N:ℝ)*a^2/2)*Z (gaussian N D) d := by
  have he : MeasurableSet {t : ℝ | a ≤ |t|} :=
    (isClosed_le continuous_const continuous_id'.abs).measurableSet
  obtain ⟨int,eq⟩ := insert_event (gaussian_support N D) d he
  simp only [Set.mem_setOf_eq] at eq
  rw [eq,Z,← integral_const_mul]
  apply integral_mono_ae int ((box_mass_integrable (gaussian_support N D) d).const_mul _)
  have h (i : Fin d) : ∀ᵐ x ∂pm (gaussian N D) d, |x i| ≤ D :=
    (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin d => gaussian N D) (i:=i)).eventually
      (gaussian_support N D)
  filter_upwards [eventually_all.mpr h] with y hy
  exact mul_le_mul_of_nonneg_right (coordinate_tail N hd ha y hy) (sq_nonneg _)

end OPAC038.Compact.Powers

