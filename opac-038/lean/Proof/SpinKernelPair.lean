import SpinSlices

/-!
# Pairing bivariate Cauchy coefficients against two moment fluctuations

Both zeroth moments vanish. Coefficients supported on an axis can be
arbitrary. The product series is absolutely summable even if the two
fluctuations are taken from the same block.
-/
noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Torus.Iterated.Fitted.Spin
namespace KernelPair
variable {R D : ℝ} {A B : ℕ → ℂ} {c : ℕ → ℕ → ℂ}
def mass (R : ℝ) (A : ℕ → ℂ) (i : ℕ) : ℝ := ‖A i‖ / (2*R)^i

def Y (R : ℝ) (A : ℕ → ℂ) : ℝ := ∑' i, mass R A i

def term (c : ℕ → ℕ → ℂ) (A B : ℕ → ℂ) (ij : ℕ × ℕ) :=
  c ij.1 ij.2 * A ij.1 * B ij.2

theorem mass_nonneg (hr : 0 < R) (A : ℕ → ℂ) : 0 ≤ mass R A := by
  intro i
  change 0 ≤ ‖A i‖ / (2*R)^i
  positivity

theorem Y_pos_index (ha : A 0 = 0) (sa : Summable (mass R A)) :
    Y R A = ∑' i, ‖A (i+1)‖ / (2*R)^(i+1) := by
  rw [Y,sa.tsum_eq_zero_add]
  simp only [mass,ha,norm_zero,zero_div,zero_add]

theorem mass_summable (hr : 0 < R) {M : ℝ} (h : ∀ i, ‖A i‖ ≤ M * R^i) :
    Summable (mass R A) := by
  have g := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left M
  refine .of_nonneg_of_le (mass_nonneg hr _) (fun i => ?_) g
  unfold mass
  rw [div_le_iff₀ (by positivity),mul_assoc,← mul_pow,one_div,inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact h i

/-- A pure function of either variable contributes zero. No estimates
    on the two Taylor axes are required. -/
theorem axis_invariant (ha : A 0 = 0) (hb : B 0 = 0) {d : ℕ → ℕ → ℂ}
    (e : ∀ i j, 0 < i → 0 < j → c i j = d i j) :
    term c A B = term d A B := by
  funext ij
  rcases ij with ⟨i,j⟩
  by_cases hi : i = 0
  · simp [term,hi,ha]
  by_cases hj : j = 0
  · simp [term,hj,hb]
  simp only [term,e i j (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj)]

theorem term_bound (hr : 0 < R) (hd : 0 ≤ D)
    (ha : A 0 = 0) (hb : B 0 = 0)
    (hc : ∀ i j, 0 < i → 0 < j → ‖c i j‖ ≤ D/(4*R)^(i+j)) (ij : ℕ × ℕ) :
    ‖term c A B ij‖ ≤ D/4 * (mass R A ij.1 * mass R B ij.2) := by
  rcases ij with ⟨i,j⟩
  by_cases hi : i = 0
  · simp [term,mass,hi,ha]
  by_cases hj : j = 0
  · simp [term,mass,hj,hb]
  have ht : (4:ℝ) ≤ 2^(i+j) := by
    exact (show (4:ℝ) = 2^2 by norm_num).trans_le
      (pow_le_pow_right₀ (by norm_num) (show 2 ≤ i+j by omega))
  have cv : ‖c i j‖ ≤ D / (4 * (2*R)^(i+j)) := by
    refine (hc i j (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj)).trans
        (div_le_div_of_nonneg_left hd (by positivity) ?_)
    rw [show 4*R = 2*(2*R) by ring,mul_pow 2 (2*R)]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  simp only [term,norm_mul,mass]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cv (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
  rw [pow_add]
  field_simp
  <;> ring

/-- The gain of four comes from positive degrees in both variables. -/
theorem bound (hr : 0 < R) (hd : 0 ≤ D)
    (ha : A 0 = 0) (hb : B 0 = 0)
    (sa : Summable (mass R A)) (sb : Summable (mass R B))
    (hc : ∀ i j, 0 < i → 0 < j → ‖c i j‖ ≤ D/(4*R)^(i+j)) :
    Summable (fun ij => ‖term c A B ij‖) ∧
    ‖∑' ij, term c A B ij‖ ≤ D/4 * (Y R A * Y R B) := by
  have p := sa.mul_of_nonneg sb (mass_nonneg hr _) (mass_nonneg hr _)
  have g := p.mul_left (D/4)
  have t := term_bound hr hd ha hb hc
  have s := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) t g
  refine ⟨s,(norm_tsum_le_tsum_norm s).trans ?_⟩
  exact (s.tsum_le_tsum t g).trans_eq (by
    rw [tsum_mul_left,← sa.tsum_mul_tsum sb p]; rfl)

open OPAC038.Compact.Powers

def fluct (μ : Measure ℝ) (R : ℝ) {r : ℕ} (x : Fin r → ℝ) : ℕ → ℂ
  | 0 => 0
  | j+1 => (↑(Compact.Powers.S (clippedPower R j) x - Compact.Powers.average μ r (clippedPower R j)) : ℂ)

variable {μ : Measure ℝ} {r : ℕ}

theorem fluct_summable [IsProbabilityMeasure (law μ r)]
    (z : 0 < Z μ r) (hr : 0 < R) (x : Fin r → ℝ) :
    Summable (mass R (fluct μ R x)) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [mass,fluct,Complex.norm_real,Real.norm_eq_abs] using clipped_summable z hr x

theorem fluct_Y [IsProbabilityMeasure (law μ r)]
    (z : 0 < Z μ r) (hr : 0 < R) (x : Fin r → ℝ) :
    Y R (fluct μ R x) = clipped μ r R x := by
  rw [Y_pos_index rfl (fluct_summable z hr x)]
  simp only [fluct,Complex.norm_real,Real.norm_eq_abs,clipped]

theorem clipped_bound {ν : Measure ℝ} {k : ℕ}
    [IsProbabilityMeasure (law μ r)] [IsProbabilityMeasure (law ν k)]
    (z : 0 < Z μ r) (w : 0 < Z ν k) (hr : 0 < R) (hd : 0 ≤ D)
    (x : Fin r → ℝ) (y : Fin k → ℝ)
    (hc : ∀ i j, 0 < i → 0 < j → ‖c i j‖ ≤ D/(4*R)^(i+j)) :
    Summable (fun ij => ‖term c (fluct μ R x) (fluct ν R y) ij‖) ∧
    ‖∑' ij, term c (fluct μ R x) (fluct ν R y) ij‖ ≤
      D/4 * (clipped μ r R x * clipped ν k R y) := by
  rw [← fluct_Y z hr x,← fluct_Y w hr y]
  exact bound hr hd rfl rfl (fluct_summable z hr x) (fluct_summable w hr y) hc

#print axioms axis_invariant
#print axioms mass_summable
#print axioms bound
#print axioms clipped_bound
end KernelPair
end OPAC038.Torus.Iterated.Fitted.Spin
