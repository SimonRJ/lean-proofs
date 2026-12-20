import Torus

/-!
# From local exponential moments to the negative count of a fixed row

All estimates refer to the torus density in Torus.lean. The last result is
conditional on CofinalCoverage. All analytic hypotheses remain explicit.
-/
noncomputable section
open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate
namespace OPAC038.Torus
open Character Reflection EqualBlock WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r : ℕ}

namespace Dominance
open Chart Spread

/-- Pointwise complex error, in a form compatible with exponential moments. -/
theorem exp_difference (z : ℂ) : ‖Complex.exp z - 1‖ ≤ 3 * (Real.exp ‖z‖ - 1) := by
  have h := Real.add_one_le_exp ‖z‖
  by_cases a : ‖z‖ ≤ 1
  · linarith only [h, Complex.norm_exp_sub_one_le a, norm_nonneg z]
  · have b := norm_sub_le (Complex.exp z) 1
    rw [norm_one] at b
    linarith only [h,a,b,Complex.norm_exp_le_exp_norm z]

theorem scale_exp (x : ℝ) : 100000 * (Real.exp x - 1) ≤ Real.exp (100001*x) := by
  have e := Real.exp_pos x
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) e.le
  have b := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (100000*x)) e.le
  rw [← Real.exp_add,neg_add_cancel, Real.exp_zero] at a
  rw [← Real.exp_add,show 100000*x+x=100001*x by ring] at b
  linarith only [a,b,e]

variable {k : ℕ}

theorem weighted_exp (z : ℂ) (w y : Fin k → ℝ)
    (h₀ : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1)
    (hy : 100001 * ‖z‖ ≤ ∑ i, w i * y i) :
    100000 * ‖Complex.exp z - 1‖ ≤ 3 * ∑ i, w i * Real.exp (y i) := by
  have a := convexOn_exp.map_sum_le (t := Finset.univ) (w := w) (p := y)
      (fun i _ => h₀ i) h₁ (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at a
  have b := Real.exp_le_exp.mpr hy
  linarith only [a,b,scale_exp ‖z‖,exp_difference z]

/-- A local logarithmic model with a separate exterior budget. The Yᵢ may
    be dependent. Only their individual integrals are used. -/
structure Model (D : Param r) (F : T r → ℂ) (U V : T r → ℝ)
    (w : Fin k → ℝ) (Y : Fin k → T r → ℝ) : Prop where
  ui : Integrable U
  un : ∀ x, 0 ≤ U x
  up : 0 < ∫ x, U x
  vi : Integrable V
  vn : ∀ x, 0 ≤ V x
  vs : 10000 * (∫ x, V x) ≤ ∫ x, U x
  wn : ∀ i, 0 ≤ w i
  ws : ∑ i, w i = 1
  ym : ∀ i, Integrable (fun x => Real.exp (Y i x) * U x)
  yb : ∀ i, (∫ x, Real.exp (Y i x) * U x) ≤ 10 * (∫ x, U x)
  cluster : ∀ x, 0 < U x → Near D x (1/400)
  globalSpread : ∀ x, Near D x 9
  exterior : ∀ x, U x = 0 → ‖F x‖ ≤ V x
  interior : ∀ x, 0 < U x → ∃ z : ℂ, F x = Complex.exp z * (U x:ℂ) ∧
      100001 * ‖z‖ ≤ ∑ i, w i * Y i x

variable {U V : T r → ℝ} {D : Param r} {F : T r → ℂ}
    {w : Fin k → ℝ} {Y : Fin k → T r → ℝ}

theorem error_point (h : Model D F U V w Y) (x : T r) :
    100000 * ‖F x - (U x:ℂ)‖ ≤
    100000 * V x + 3 * ∑ i, w i * (Real.exp (Y i x) * U x) := by
  rcases (h.un x).eq_or_lt with a|a
  · have b := h.exterior x a.symm
    simp only [← a, Complex.ofReal_zero, sub_zero, mul_zero, Finset.sum_const_zero,
      add_zero]
    linarith
  obtain ⟨z,hz,hb⟩ := h.interior x a
  have t := mul_le_mul_of_nonneg_right
    (weighted_exp z w (fun i => Y i x) h.wn h.ws hb) a.le
  rw [hz, ← sub_one_mul, norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos a]
  rw [mul_assoc 3, Finset.sum_mul] at t
  simp only [mul_assoc] at t
  exact t.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (h.vn x)))

theorem expected (h : Model D F U V w Y) :
    (∫ x, ∑ i, w i * (Real.exp (Y i x) * U x)) ≤ 10 * (∫ x, U x) := by
  rw [integral_finset_sum _ (fun i _ => (h.ym i).const_mul (w i))]
  calc
    _ ≤ ∑ i, w i * (10 * (∫ x, U x)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h.yb i) (h.wn i)
    _ = _ := by rw [← Finset.sum_mul,h.ws,one_mul]

theorem close (h : Model D F U V w Y) (hf : Integrable F) : Close D F U := by
  refine ⟨h.ui,h.un,h.up,h.cluster,h.globalSpread,?_⟩
  have hi := (hf.sub (asC h.ui)).norm.const_mul (100000:ℝ)
  have hi' := integrable_finset_sum Finset.univ
    (fun i _ => (h.ym i).const_mul (w i))
  have hv := h.vi.const_mul (100000:ℝ)
  have hs := hi'.const_mul (3:ℝ)
  have a := integral_mono hi (hv.add hs) (error_point h)
  simp only [Pi.add_apply,Pi.sub_apply] at a
  rw [integral_const_mul, integral_add hv hs, integral_const_mul,integral_const_mul] at a
  linarith only [a,expected h,h.vs,h.up]

open Singletons PartitionTail Reduction

/-- A certificate for a *single* cycle profile. -/
def Controlled (n : ℕ) (row ks : List ℕ) (μ : ℕ → ℕ) : Prop :=
  ∃ (D : Param (rank row)) (U V : T (rank row) → ℝ)
      (k : ℕ) (w : Fin k → ℝ) (Y : Fin k → T (rank row) → ℝ),
    Model D (density n μ row ks D) U V w Y

theorem column (n M : ℕ) (row ks : List ℕ) (μ : ℕ → ℕ)
    (lim : ks.sum = rank row) (same : matchesAt (target row) 0 ks)
    (upper : rank row * rank row ≤ M) (singleton : 1 ≤ μ 1)
    (hc : Controlled n row ks μ) : exception M n row μ = false := by
  obtain ⟨D,_,_,_,_,_,h⟩ := hc
  have hf := (moments_AB n μ row ks D lim same).1
  exact good_column n M μ row ks D lim same upper singleton (close h hf)

/-- Only the singleton window must be covered. The same row and block list
    serve every profile. The chart itself may depend on the profile. -/
structure Coverage (n M : ℕ) (row ks : List ℕ) (bad : (ℕ → ℕ) → Bool) : Prop where
  large : threshold ≤ M
  lowerSquare : M*M ≤ n+M
  upperSquare : n ≤ M*M+M
  valid : Valid n row
  last : row.getLast? = some 1
  lim : ks.sum = rank row
  same : matchesAt (target row) 0 ks
  lower : 16*M ≤ 25*(rank row * rank row)
  upper : rank row * rank row ≤ M
  scarce : 1000 * ((columns n).filter bad).length ≤ 35 * p n
  onWindow : ∀ μ, Profile n μ → window (cut M) μ = true → bad μ = false →
    Controlled n row ks μ

variable {n M : ℕ} {row ks : List ℕ} {bad : (ℕ → ℕ) → Bool}

theorem single_row (h : Coverage n M row ks bad) :
    2 * negCount n row ≥ p n ∧ signCount n < negCount n row := by
  have supply := singleton_mass M n h.large h.lowerSquare h.upperSquare
  have ct := Typical.union (columns n) (window (cut M)) bad (negative n row) (by
    intro μ hμ hw hb
    have model := h.onWindow μ ((mem_columns n μ).mp hμ) hw hb
    have one : 1 ≤ μ 1 := (of_decide_eq_true hw).1
    have cert := column n M row ks μ h.lim h.same h.upper one model
    have a := h.large
    unfold threshold slack at a
    exact below M n row μ h.last (by omega) h.lower cert hw)
  have enough : 10 ≤ M := by
    have a := h.large
    unfold threshold slack at a
    omega
  have sq := Nat.mul_le_mul_right M enough
  have sn : 2 * signCount n < p n :=
    SignRow.sign_lt_half n (by have := h.lowerSquare; omega)
  have small := h.scarce
  unfold negCount
  omega

/-- Open analytic obligation, in its weaker, cofinal form. -/
def CofinalCoverage : Prop :=
  ∀ b : ℕ, ∃ n M row ks bad, b ≤ n ∧ Coverage n M row ks bad

theorem individual (h : CofinalCoverage) (b : ℕ) :
    ∃ n ≥ b, ∃ row, Valid n row ∧ signCount n < negCount n row := by
  obtain ⟨n,M,row,ks,bad,hn,hc⟩ := h b
  exact ⟨n,hn,row,hc.valid,(single_row hc).2⟩

theorem consequence (h : CofinalCoverage) : ¬EventualMaximum := by
  rintro ⟨b,hb⟩
  obtain ⟨n,hn,row,hv,win⟩ := individual h b
  exact Nat.not_lt_of_le (hb n hn row hv) win

end Dominance

end OPAC038.Torus
