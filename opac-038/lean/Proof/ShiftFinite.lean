import ShiftPlain
import ShiftDensity
import ShiftDisc

/-!
# Finiteness of the replacement integral for the pivot comparison

For fixed data the scalar low modes are bounded by compactness. The
discriminant estimate controls the apparent poles from the removed Weyl
factors, and the reference waves cost at most the number of top nodes.
The resulting bound proves finiteness, with no claim of uniform smallness.
-/
noncomputable section
open MeasureTheory Real Finset UnitAddTorus
namespace OPAC038.Shift
open Torus Torus.Chart Tilt Tilt.Sweep WindowLaw Outlier Clipped EqualBlock Reflection
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {N d J n M : ℕ} {H : ℝ} {row t : List ℕ}

/-- The low modes and monomial, with no Weyl factors or Jacobian. -/
def lowScalar (J : ℕ) (f : ℕ → ℕ) (row : List ℕ) (Q : Param (rank row))
    (U : T (rank row)) : ℂ :=
  mon (Q.radius U) (Character.target row) U * (Torus.S (Q.radius U) 1 U)^(f 1-1) *
    highProduct (Q.radius U) f (J-1) U

theorem lowScalar_bound (J : ℕ) (f : ℕ → ℕ) (row : List ℕ) (Q : Param (rank row)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U, ‖lowScalar J f row Q U‖ ≤ C := by
  have c : Continuous (lowScalar J f row Q) :=
    ((kc Q _).mul ((Sector.size_cont Q 1).pow _)).mul (Phase.high_cont Q f _)
  let F : C(T (rank row),ℂ) := ⟨_,c⟩
  exact ⟨‖F‖,norm_nonneg _,fun U => ContinuousMap.norm_coe_le_norm F U⟩

theorem lowScalar_eq (M J : ℕ) (f : ℕ → ℕ) (row ks : List ℕ) (U : T (rank row)) :
    let Q := Pivot.path M ks (rank row)
    let ρ := Q.radius U
    ‖Chart.density J f row ks Q U‖ = ‖lowScalar J f row Q U‖ *
      ‖discriminant ρ (reverseAll 0 ks) U * discriminant ρ (roots (rank row)) U‖ := by
  simp only [Chart.density,Pivot.pivot_jac,mul_one,Torus.weight,Torus.polynomial,lowScalar,
    norm_mul]
  ring

theorem top_reference_cap (X : Fin N → ℝ) (d J : ℕ) (f : ℕ → ℕ) :
    Outlier.product d J f X ≤ (N:ℝ)^(∑ k ∈ Outlier.band d J, f k) := by
  rw [Outlier.product,← Finset.prod_pow_eq_pow_sum]
  apply prod_le_prod (fun _ _ => by positivity)
  intro k _
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  simp_rw [Complex.norm_exp_ofReal_mul_I]
  simp

theorem finite_upper {m : ℕ} (F : T m → ℝ) (A : Set (T m)) {C : ℝ}
    (b : ∀ U, F U ≤ C) : (∫⁻ U in A, ENNReal.ofReal (F U)) < ⊤ := by
  apply lt_of_le_of_lt (lintegral_mono fun U => ENNReal.ofReal_le_ofReal (b U))
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

section
variable (S : Sampling d n M) (hn : Saddle.startBlock M ≤ rank row)
    (len : (Saddle.startBlock M::t).sum = rank row) (hr : rank row - Saddle.startBlock M ≤ M)
    (c : Cut (radius M H))

include S hn len hr c in
theorem pivot_replacement_bound (f : ℕ → ℕ) (x : ℕ) :
    ∃ B : ℝ, ∀ U, replacement (pivotFrame S hn len hr c U) d f x row
      (Saddle.startBlock M::t) (Pivot.path M (Saddle.startBlock M::t) (rank row)) U ≤ B := by
  have mp : 0 < M := by have := big_M S;omega
  obtain ⟨C,pc,disc⟩ := disc_touched mp hn t
  let Q := Pivot.path M (Saddle.startBlock M::t) (rank row)
  obtain ⟨L,pl,b⟩ := lowScalar_bound (standard M) f row Q
  refine ⟨L*C*(Saddle.startBlock M:ℝ)^(∑ k ∈ Outlier.band d (standard M), f k),?_⟩
  intro U
  let p := pivotFrame S hn len hr c U
  have z : 0 ≤ touched M p.X p.s p.a p.I := touched_nonneg _ _ _ _ _
  have e : residual p f x row (Saddle.startBlock M::t) Q U ≤ L*C := by
    have s : p.s = 0 := rfl
    unfold residual
    rw [show (∑ i, p.s i) = 0 by simp [s],mul_zero,Real.exp_zero,mul_one]
    rcases z.eq_or_lt with q|q
    · rw [← q,div_zero]
      exact mul_nonneg pl pc
    apply (div_le_iff₀ q).mpr
    unfold Q
    rw [lowScalar_eq,mul_assoc L]
    exact mul_le_mul (b U) (disc U (radius M H) p.I) (norm_nonneg _) pl
  have r : p.reference d f x ≤ (Saddle.startBlock M:ℝ)^(∑ k ∈ Outlier.band d (standard M), f k) := by
    rw [show p.reference d f x = _ from pivotFrame_reference S hn len hr c U f x]
    exact top_reference_cap _ _ _ _
  exact mul_le_mul e r (p.ref_nn _ _ _) (mul_nonneg pl pc)

include S hn len hr c in
theorem pivot_replacement_finite (f : ℕ → ℕ) (x : ℕ) (A : Set (T (rank row))) :
    (∫⁻ U in A, ENNReal.ofReal (replacement (pivotFrame S hn len hr c U) d f x row
      (Saddle.startBlock M::t) (Pivot.path M (Saddle.startBlock M::t) (rank row)) U)) < ⊤ := by
  obtain ⟨_,bound⟩ := pivot_replacement_bound (row:=row) S hn len hr c f x
  exact finite_upper _ A bound

end

end OPAC038.Shift

