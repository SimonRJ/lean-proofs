import ShiftPaid
import ShiftResidual

/-!
Pointwise and integrated comparisons of the actual density. The remaining
reference integrand uses the full low-frequency residual of the same row.
The result with an extended integral does not require a measurability
assumption on an arbitrary choice of reference nodes. Its right-hand
side is not asserted to be finite or small.
-/
noncomputable section
open MeasureTheory Real Finset UnitAddTorus
namespace OPAC038.Shift
open Torus Torus.Chart Tilt Tilt.Sweep Tilt.Growth Tilt.Layout WindowLaw Outlier
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {M n u r x y : ℕ} {H C : ℝ} {f : ℕ → ℕ} {L row ks : List ℕ}

def replacement (p : Frame M H r) (d : ℕ) (f : ℕ → ℕ) (x : ℕ) (row ks : List ℕ)
    (Q : Param (rank row)) (U : T (rank row)) :=
  residual p f x row ks Q U * p.reference d f x

theorem replacement_nn (p : Frame M H r) (d : ℕ) (f : ℕ → ℕ) (x : ℕ) (row ks : List ℕ)
    (Q : Param (rank row)) (U : T (rank row)) :
    0 ≤ replacement p d f x row ks Q U :=
  mul_nonneg (residual_nonneg _ _ _ _ _ _ _) (p.ref_nn _ _ _)

theorem Frame.density_paid (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Sweep.Regular (index u) M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T M)
    (cap : 10737418240*(C+H+2) ≤ H^2) (p : Frame M H r) (out : 1 ≤ p.m)
    (Q : Param (rank row)) (U : T (rank row)) (split : Split (Q.radius U) U p.X p.s p.a p.A)
    (ks : List ℕ) :
    exp (C*Saddle.startBlock M*p.m) * ‖Chart.density n f row ks Q U‖ ≤
      exp (-((Saddle.startBlock M:ℝ)*p.m)) * replacement p (index u) f x row ks Q U := by
  rw [p.density (row:=row) split S hf e.estimates x ks,replacement,mul_left_comm,
    mul_left_comm (exp (-((Saddle.startBlock M:ℝ)*p.m)))]
  exact mul_le_mul_of_nonneg_left (p.paid h S g B hf e large size cap out)
    (residual_nonneg _ _ _ _ _ _ _)

theorem Frame.density_decay (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Sweep.Regular (index u) M f)
    (large : 10^11 ≤ H) (size : H ≤ Saddle.T M)
    (p : Frame M H r) (out : 1 ≤ p.m)
    (Q : Param (rank row)) (U : T (rank row)) (split : Split (Q.radius U) U p.X p.s p.a p.A)
    (ks : List ℕ) :
    ‖Chart.density n f row ks Q U‖ ≤ exp (-(Saddle.startBlock M:ℝ)) *
      replacement p (index u) f x row ks Q U := by
  have cap : 10737418240*(0+H+2) ≤ H^2 := by
    linarith only [large,mul_le_mul_of_nonneg_right large (show 0 ≤ H by linarith)]
  have b := p.density_paid (row:=row) h S g B hf e (by linarith) size cap out Q U split ks
  simp only [zero_mul,Real.exp_zero,one_mul] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_right _ (replacement_nn _ _ _ _ _ _ _ _)
  exact Real.exp_le_exp.mpr (neg_le_neg
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast out)))

/-- The integral on the left is an ordinary finite integral whenever
the block sizes match the row, by Chart.moments_AB. -/
theorem density_integral (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Sweep.Regular (index u) M f)
    (large : 10^11 ≤ H) (size : H ≤ Saddle.T M)
    (Q : Param (rank row)) (P : T (rank row) → Frame M H r) (ks : List ℕ)
    (A : Set (T (rank row))) (meas : MeasurableSet A)
    (out : ∀ U ∈ A, 1 ≤ (P U).m)
    (split : ∀ U ∈ A, Split (Q.radius U) U (P U).X (P U).s (P U).a (P U).A)
    (integrable : Integrable (Chart.density n f row ks Q)) :
    ENNReal.ofReal (∫ U in A, ‖Chart.density n f row ks Q U‖) ≤
      ENNReal.ofReal (exp (-(Saddle.startBlock M:ℝ))) *
        ∫⁻ U in A, ENNReal.ofReal (replacement (P U) (index u) f x row ks Q U) := by
  rw [ofReal_integral_eq_lintegral_ofReal integrable.norm.integrableOn
    (ae_of_all _ fun _ => norm_nonneg _)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem meas] with U hU
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal ((P U).density_decay (row:=row) h S g B hf e large size
    (out U hU) Q U (split U hU) ks)

end OPAC038.Shift
