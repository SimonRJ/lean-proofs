import TailClosure
import ShiftLength
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Independent centred phase statistics in the compact model

Each block has its own probability space. The weighted second moment
includes the exponential of the absolute scaled phase on that block.
The full sum is taken under the product measure. No independence of
blocks in the original contour density is asserted.
-/

noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Compact
open Tilt Tilt.Sweep Tilt.Growth

theorem exp_remainder (x : ℝ) : exp x ≤ 1+x+x^2*exp |x| := by
  have e : 1 ≤ exp |x| := Real.one_le_exp_iff.mpr (abs_nonneg x)
  rcases le_total |x| 1 with h|h
  · have a := (abs_le.mp (abs_exp_sub_one_sub_id_le h)).2
    linarith only [a,mul_le_mul_of_nonneg_left e (sq_nonneg x)]
  rcases le_total 0 x with p|p
  · rw [abs_of_nonneg p] at h ⊢
    linarith only [p,mul_le_mul_of_nonneg_right (one_le_pow₀ h (n:=2)) (exp_pos x).le]
  rw [abs_of_nonpos p] at h
  have a : -x ≤ x^2 := by nlinarith only [h]
  linarith only [a,exp_le_one_iff.mpr p,mul_le_mul_of_nonneg_left e (sq_nonneg x)]

/-- The input needed from one block, including integrability. -/
structure Centered {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (W : E → ℝ) (b : ℝ) : Prop where
  wi : Integrable W μ
  mean : (∫ x, W x ∂μ) = 0
  ri : Integrable (fun x => W x ^ 2 * exp |W x|) μ
  moment : (∫ x, W x ^ 2 * exp |W x| ∂μ) ≤ b

section Single
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {W : E → ℝ} {b : ℝ}

theorem Centered.neg (h : Centered μ W b) : Centered μ (fun x => -W x) b := by
  refine ⟨h.wi.neg,?_,?_,?_⟩
  · rw [integral_neg,h.mean,neg_zero]
  · simpa only [neg_sq,abs_neg] using h.ri
  · simpa only [neg_sq,abs_neg] using h.moment

theorem Centered.mgf [IsProbabilityMeasure μ] (h : Centered μ W b) :
    Integrable (fun x => exp (W x)) μ ∧ (∫ x, exp (W x) ∂μ) ≤ exp b := by
  have c : Integrable (fun _ : E => (1:ℝ)) μ := integrable_const _
  have a : Integrable (fun x => 1+W x) μ := c.add h.wi
  have major : Integrable (fun x => 1+W x+W x^2*exp |W x|) μ := a.add h.ri
  have pos : Integrable (fun x => exp (W x)) μ := by
    apply major.mono' (continuous_exp.comp_aestronglyMeasurable h.wi.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_remainder _
  refine ⟨pos,?_⟩
  apply (integral_mono pos major (fun x => exp_remainder (W x))).trans
  rw [integral_add a h.ri,integral_add c h.wi,h.mean,integral_const]
  simp [measureReal_def]
  linarith only [h.moment,Real.add_one_le_exp b]

end Single

section Independent
variable {n : ℕ} {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : (i : Fin n) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (W : (i : Fin n) → E i → ℝ) {K v : ℝ}

theorem positive_moment (h : ∀ i, Centered (μ i) (W i) (K*v^2)) :
    Integrable (fun x : (i : Fin n) → E i => exp (∑ i, W i (x i))) (Measure.pi μ) ∧
    (∫ x : (i : Fin n) → E i, exp (∑ i, W i (x i)) ∂Measure.pi μ) ≤
      exp ((n:ℝ)*K*v^2) := by
  letI : ∀ i, MeasureSpace (E i) := fun i => {volume := μ i}
  letI : ∀ i, IsFiniteMeasure (volume : Measure (E i)) :=
    fun i => inferInstanceAs (IsFiniteMeasure (μ i))
  let G := fun (i : Fin n) (x : E i) => exp (W i x)
  have hi : ∀ i, Integrable (G i) := fun i => (h i).mgf.1
  simp_rw [Real.exp_sum]
  refine ⟨Integrable.fintype_prod_dep hi,?_⟩
  have eq : (∫ x : (i : Fin n) → E i, ∏ i, G i (x i) ∂Measure.pi μ) =
      ∏ i, ∫ y, G i y ∂μ i := integral_fintype_prod_eq_prod (Fin n) G
  change (∫ x : (i : Fin n) → E i, ∏ i, G i (x i) ∂Measure.pi μ) ≤ _
  have ee : (∏ _i : Fin n, exp (K*v^2)) = exp ((n:ℝ)*K*v^2) := by
    rw [prod_const,card_univ,Fintype.card_fin,mul_assoc,exp_nat_mul]
  rw [eq,← ee]
  exact prod_le_prod (fun _ _ => integral_nonneg fun _ => (exp_pos _).le)
    (fun i _ => (h i).mgf.2)

theorem signed_moments (h : ∀ i, Centered (μ i) (W i) (K*v^2)) :
    ((∫ x : (i : Fin n) → E i, exp (∑ i, W i (x i)) ∂Measure.pi μ) ≤
      exp ((n:ℝ)*K*v^2)) ∧
    ((∫ x : (i : Fin n) → E i, exp (-(∑ i, W i (x i))) ∂Measure.pi μ) ≤
      exp ((n:ℝ)*K*v^2)) := by
  refine ⟨(positive_moment μ W h).2,?_⟩
  simpa only [Finset.sum_neg_distrib] using
    (positive_moment μ (fun i x => -W i x) fun i => (h i).neg).2

theorem absolute_moment (h : ∀ i, Centered (μ i) (W i) (K*v^2)) :
    Integrable (fun x : (i : Fin n) → E i => exp |∑ i, W i (x i)|) (Measure.pi μ) ∧
    (∫ x : (i : Fin n) → E i, exp |∑ i, W i (x i)| ∂Measure.pi μ) ≤
      2 * exp ((n:ℝ)*K*v^2) := by
  let F := fun x : (i : Fin n) → E i => ∑ i, W i (x i)
  have a : Integrable (fun x => exp (F x)) (Measure.pi μ) := (positive_moment μ W h).1
  have b : Integrable (fun x => exp (-(F x))) (Measure.pi μ) := by
    simpa only [F,Finset.sum_neg_distrib] using
      (positive_moment μ (fun i x => -W i x) fun i => (h i).neg).1
  have ai : Integrable (fun x => exp |F x|) (Measure.pi μ) := by
    have eq : (fun x => exp |F x|) = ((fun x => exp (F x)) ⊔ (fun x => exp (-(F x)))) := by
      funext x
      change exp |F x| = max (exp (F x)) (exp (-(F x)))
      rcases le_total 0 (F x) with p|p
      · rw [abs_of_nonneg p,max_eq_left (exp_le_exp.mpr (by linarith))]
      · rw [abs_of_nonpos p,max_eq_right (exp_le_exp.mpr (by linarith))]
    rw [eq]
    exact a.sup b
  refine ⟨ai,?_⟩
  have cmp : (fun x => exp |F x|) ≤
      (fun x => exp (F x)) + (fun x => exp (-(F x))) := by
    intro x
    change exp |F x| ≤ exp (F x) + exp (-F x)
    rcases le_total 0 (F x) with p|p
    · rw [abs_of_nonneg p];exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos p];exact le_add_of_nonneg_left (exp_pos _).le
  apply (integral_mono ai (a.add b) cmp).trans
  simp only [Pi.add_apply,integral_add a b,two_mul]
  exact add_le_add (signed_moments μ W h).1 (signed_moments μ W h).2

end Independent

/-- A threshold independent of the spaces, laws, statistics, row
    heights and chosen degree. The bound leaves slack for combination
    with other errors. -/
theorem uniform_phase (K : ℝ) (hk : 0 ≤ K) :
    ∃ u₀ : ℕ, ∀ u n M : ℕ, u₀ ≤ u → Sampling (index u) n M →
      ∀ t (g : Recipe M t) (Y : Heights M t),
      ∀ {E : Fin (plan g Y).ks.length → Type*} [∀ i, MeasurableSpace (E i)]
        (μ : (i : Fin (plan g Y).ks.length) → Measure (E i))
        [∀ i, IsProbabilityMeasure (μ i)]
        (W : (i : Fin (plan g Y).ks.length) → E i → ℝ),
        (∀ i, Centered (μ i) (W i) (K*(step M)^2)) →
        Integrable (fun x : (i : Fin (plan g Y).ks.length) → E i =>
          exp |∑ i, W i (x i)|) (Measure.pi μ) ∧
        (∫ x : (i : Fin (plan g Y).ks.length) → E i,
          exp |∑ i, W i (x i)| ∂Measure.pi μ) ≤ 10 := by
  obtain ⟨u₀,hu⟩ := Shift.block_square_small (by positivity : 0 < 1/(2*(K+1)))
  refine ⟨u₀,?_⟩
  intro u n M h S t g Y E _ μ _ W stat
  have small := (lt_div_iff₀ (by positivity : 0 < 2*(K+1))).mp (hu u n M h S t g Y)
  have b : ((plan g Y).ks.length:ℝ) * K * (step M)^2 ≤ 1/2 := by
    linarith only [small,show 0 ≤ ((plan g Y).ks.length:ℝ)*(step M)^2 by positivity]
  have e : exp (1/2) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  obtain ⟨hi,a⟩ := absolute_moment μ W stat
  exact ⟨hi,a.trans (by linarith only [e,exp_le_exp.mpr b])⟩

end OPAC038.Compact

