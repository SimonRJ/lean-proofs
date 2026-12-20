import CompactPowers

/-!
A squared exponential moment from the ordinary exponential moments.
On each bounded interval a finite mixture of exponential functions suffices.
A compact box supplies the upper summation limit. The final bound does not
depend on that limit, the rank, or the one-dimensional weight.
-/
noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Compact.Powers
open ExpTilt Ensemble

def standard (μ : Measure ℝ) (r : ℕ) (f : ℝ → ℝ) (L D : ℝ) (x : Fin r → ℝ) :=
  (S f x - average μ r f) / (L * D)

theorem standard_cont (μ : Measure ℝ) (r : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (L D : ℝ) :
    Continuous (standard μ r f L D) :=
  ((obs_cont hf).sub continuous_const).div_const _

def line (t x : ℝ) := exp (t*x - t^2/2)
def fee (k : ℕ) := 3 * (4/5:ℝ)^k
def term (k : ℕ) (x : ℝ) := fee k * (line k x + line (-(k:ℝ)) x)

theorem fee_bound (k : ℕ) : exp (3/4 - (k:ℝ)/4) ≤ fee k := by
  have a : exp (1/2) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have b : exp (1/4) ≤ 4/3 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have v : exp (3/4) ≤ 3 := by
    rw [show (3:ℝ)/4 = 1/2+1/4 by ring,exp_add]
    exact (mul_le_mul a b (exp_pos _).le (by norm_num)).trans (by norm_num)
  have c : exp (-(1:ℝ)/4) ≤ 4/5 := by
    rw [neg_div,exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp (1/4)]
  rw [show (3:ℝ)/4 - k/4 = 3/4 + k*(-1/4) by ring,exp_add,exp_nat_mul,fee]
  exact mul_le_mul v (pow_le_pow_left₀ (exp_pos _).le c _) (by positivity) (by norm_num)

theorem cover {K : ℕ} {x : ℝ} (h : |x| < K) :
    exp (x^2/8) ≤ ∑ k ∈ range K, term k x := by
  let k := ⌊|x|⌋₊
  have a : (k:ℝ) ≤ |x| := Nat.floor_le (abs_nonneg _)
  have b : |x| < k+1 := Nat.lt_floor_add_one _
  have m : k ∈ range K := mem_range.mpr ((Nat.cast_lt (α:=ℝ)).mp (a.trans_lt h))
  have u : x^2/8 ≤ 3/4 - (k:ℝ)/4 + (k*|x| - (k:ℝ)^2/2) := by
    have w : (|x|-(k:ℝ))^2 ≤ 1 := by
      have z := pow_le_pow_left₀ (sub_nonneg.mpr a) (by linarith : |x|-(k:ℝ) ≤ 1) 2
      simpa using z
    nlinarith only [w,a,sq_abs x,sq_nonneg (|x|-1/2)]
  apply le_trans _ (Finset.single_le_sum (f:=fun i => term i x)
    (fun i _ => by unfold term fee line; positivity) m)
  have p : exp (k*|x| - (k:ℝ)^2/2) ≤ line k x + line (-(k:ℝ)) x := by
    rcases le_total 0 x with e|e
    · rw [abs_of_nonneg e]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos e, mul_neg, ← neg_mul, ← neg_sq (k:ℝ)]
      exact le_add_of_nonneg_left (exp_pos _).le
  apply (Real.exp_le_exp.mpr u).trans
  rw [Real.exp_add]
  exact mul_le_mul (fee_bound k) p (exp_pos _).le (by unfold fee; positivity)

theorem total_fee (K : ℕ) : ∑ k ∈ range K, fee k ≤ 15 := by
  have e : (∑ k ∈ range K, fee k) + 15*(4/5:ℝ)^K = 15 := by
    induction K with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ,fee,pow_succ]
      linarith only [ih]
  linarith only [e,show 0 ≤ (4/5:ℝ)^K by positivity]

variable {μ : Measure ℝ} [IsFiniteMeasure μ] [NoAtoms μ] {D : ℝ}
variable (p : μ ≠ 0) (d : 0 < D) (hs : ∀ᵐ x ∂μ, |x| ≤ D)

include p d hs in
theorem line_bound (n : ℕ) {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (hl : ∀ x y, |f x - f y| ≤ L*|x-y|) (pl : 0 < L) (t : ℝ) :
    (∫ x, delta x ^ 2 * line t (standard μ (n+1) f L D x) ∂pm μ (n+1)) ≤ Z μ (n+1) := by
  have e := (div_le_iff₀ (mass_pos p d.le hs n)).mp (subgaussian p d.le hs n hf hl (t/(L*D)))
  rw [show L^2*D^2*(t/(L*D))^2 / 2 = t^2/2 by field_simp;ring] at e
  have id (x : Point n) : delta x ^ 2 * line t (standard μ (n+1) f L D x) =
      delta x ^ 2 * exp (t/(L*D) * (S f x - average μ (n+1) f)) / exp (t^2/2) := by
    unfold line standard
    rw [exp_sub,← mul_div_assoc]
    congr 3
    ring
  simp_rw [id]
  rw [integral_div,div_le_iff₀ (exp_pos _),mul_comm (Z _ _)]
  exact e

include p d hs in
theorem square_moment (n : ℕ) {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (hl : ∀ x y, |f x - f y| ≤ L*|x-y|) (pl : 0 < L) :
    (∫ x, delta x ^ 2 * exp ((standard μ (n+1) f L D x)^2 / 8) ∂pm μ (n+1)) /
      Z μ (n+1) ≤ 30 := by
  obtain ⟨B,_,_,_⟩ := density p d.le hs n
  let X := standard μ (n+1) f L D
  have cx : Continuous X := standard_cont _ _ hf _ _
  obtain ⟨A,hA,supp⟩ := box B
  obtain ⟨C,hC⟩ := hA.exists_bound_of_continuousOn cx.continuousOn
  obtain ⟨K,kC⟩ := exists_nat_gt C
  let T (t : ℝ) (x : Point n) := delta x ^ 2 * line t (X x)
  let U (j : ℕ) (x : Point n) := fee j * (T j x + T (-(j:ℝ)) x)
  have it (t : ℝ) : Integrable (T t) (pm μ (n+1)) :=
    box_integrable B ((delta_cont.pow 2).mul
      (((continuous_const.mul cx).sub continuous_const).rexp))
  have iu (j : ℕ) : Integrable (U j) (pm μ (n+1)) :=
    ((it _).add'' (it _)).const_mul _
  have maj : (fun x => delta x ^ 2 * exp (X x ^ 2 / 8)) ≤ᵐ[pm μ (n+1)]
      (fun x => ∑ j ∈ range K, U j x) := by
    filter_upwards [supp] with x hx
    have a := hC x hx
    rw [Real.norm_eq_abs] at a
    apply (mul_le_mul_of_nonneg_left (cover (a.trans_lt kC)) (sq_nonneg (delta x))).trans
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    unfold term U T
    exact le_of_eq (by ring)
  rw [div_le_iff₀ (mass_pos p d.le hs n)]
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall
    (fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le))
    (integrable_finset_sum _ fun i _ => iu i) maj).trans
  rw [integral_finset_sum _ fun i _ => iu i]
  calc
    _ ≤ ∑ j ∈ range K, fee j * (2*Z μ (n+1)) := by
      apply sum_le_sum
      intro j _
      unfold U
      rw [integral_const_mul,integral_add (it _) (it _),two_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (line_bound p d hs n hf hl pl _) (line_bound p d hs n hf hl pl _))
        (by unfold fee;positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have z := mass_pos p d.le hs n
      linarith only [mul_le_mul_of_nonneg_right (total_fee K) z.le]

end OPAC038.Compact.Powers
