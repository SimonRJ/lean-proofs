import AllScaleSpacing
import AllScaleHeight

/-! Consecutive or more widely spaced nonzero depths differ by more
than every prescribed power of the logarithm, uniformly. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}

theorem log_power (A : ℝ) (d : ℕ) :
    ∀ᶠ n in atTop, A*(U n)^d ≤ exp (U n/198) := by
  let k := d+1
  have kp : 0 < k := by unfold k;omega
  filter_upwards [U_large.eventually (eventually_ge_atTop (A*((k:ℝ)*198)^k)),
    U_large.eventually (eventually_gt_atTop 0)] with n h q
  have o : A*(U n)^d ≤ (U n/((k:ℝ)*198))^k := by
    rw [div_pow,le_div_iff₀ (by positivity),show (U n)^k = (U n)^d * U n from pow_succ _ _]
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ U n ^ d)]
  have b := pow_le_pow_left₀ (by positivity : 0 ≤ U n/((k:ℝ)*198))
    (show U n/((k:ℝ)*198) ≤ exp (U n/((k:ℝ)*198)) by
      linarith only [Real.add_one_le_exp (U n/((k:ℝ)*198))]) k
  rw [←Real.exp_nat_mul,show (k:ℝ)*(U n/((k:ℝ)*198)) = U n/198 by field_simp;ring] at b
  exact o.trans b

theorem log_increment (h : Ready γ n) (g : Chain γ n (N n+B n) t) :
    U n/198 ≤ Tn n/(3*((t.length:ℝ)+2)) := by
  have p := h.tall_pos
  have z : √(U n) ≤ U n := Real.sqrt_le_iff.mpr
    ⟨p.le,le_self_pow₀ (by linarith only [h.tall]) (by decide)⟩
  have a := (length_bound h g).trans (mul_le_mul_of_nonneg_left z (by positivity))
  rw [le_div_iff₀ (by positivity),←h.cubeEq]
  linarith only [mul_le_mul_of_nonneg_left a p.le]

theorem ratio_gap (h : Ready γ n) (g : Chain γ n (N n+B n) t)
    {i j : ℕ} (p : 1 ≤ i) (ij : i < j) :
    depth n (t.length+1) i * exp (U n/198) ≤ depth n (t.length+1) j := by
  rw [depth,depth,if_neg (by omega : i ≠ 0),if_neg (by omega : j ≠ 0),
    Real.rpow_def_of_pos h.mass,Real.rpow_def_of_pos h.mass,
    ← Real.exp_add,Real.exp_le_exp]
  push_cast
  have d := log_increment h g
  have k : (i:ℝ)+1 ≤ j := by exact_mod_cast ij
  have w := mul_le_mul_of_nonneg_right k
    (div_nonneg h.depth_pos.le (by positivity : 0 ≤ 3*((t.length:ℝ)+2)))
  rw [show (t.length:ℝ)+1+1 = (t.length:ℝ)+2 by ring]
  change Tn n * _ + _ ≤ Tn n * _
  simp only [div_eq_mul_inv] at d w ⊢
  linarith only [w,d]

theorem depth_gap (hγ : 0 < γ) (h1 : γ < 1) (A : ℝ) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ i j : ℕ, 1 ≤ i → i < j →
        A*Tn n^d * depth n (t.length+1) i ≤ depth n (t.length+1) j := by
  filter_upwards [ready hγ h1, log_power A (3*d)] with n h b
  intro t g i j p ij
  have a : A*Tn n^d ≤ exp (U n/198) := by rw [← h.cubeEq,←pow_mul];exact b
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left a (depth_pos h p).le).trans (ratio_gap h g p ij)

#print axioms depth_gap
end OPAC038.AllScale
