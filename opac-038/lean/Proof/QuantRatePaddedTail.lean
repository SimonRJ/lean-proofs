import QuantRateTopBase
import QuantCrossBound
import QuantRatePaddedTrace

/-! The high-frequency tail remains small after displacing the laws.
The complex node displacement is included in the exponential estimate
before summing the later blocks. -/
noncomputable section
open MeasureTheory Finset Metric Real
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem high_eighth (a : Sample) (i : Fin a.tail.length) (k : ℕ) (hk : standard a.M < k) :
    exp (-(k:ℝ)*laterDepth a i / 8) ≤ 1 / (Saddle.T a.M)^2 := by
  have hl := Saddle.large a.h a.S.toSampling
  have mp : 1 ≤ (a.M:ℝ) := by exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling;omega)
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have b : Saddle.T a.M^6 ≤ √(a.M:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (Saddle.scale_power hl (by linarith only [mp])).trans
      (Real.rpow_le_rpow_of_exponent_le mp (by norm_num))
  have b' := pow_le_pow_left₀ (by positivity) b 4
  rw [← pow_mul,show (4:ℕ) = 2*2 by decide,pow_mul (√(a.M:ℝ)),Real.sq_sqrt (by positivity)] at b'
  have lo : (15:ℝ)^15 ≤ Saddle.T a.M ^ 8 := by
    have u : (1000:ℝ) ≤ Saddle.T a.M := by linarith only [a.large]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) u 8)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num)
  rw [one_pow,mul_pow,← Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*(-(k:ℝ)*laterDepth a i/8) =
    -(k:ℝ)*laterDepth a i by push_cast;ring,← pow_mul]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Saddle.T a.M^8)
  rw [mul_assoc,← pow_add,one_mul]
  exact (mul_le_mul_of_nonneg_left b' (exp_pos _).le).trans
    (by rw [mul_comm]; exact (above_decay a i k hk).trans lo)

theorem high_later_A (h : (fittedSource a f).Hierarchy (40*R))
    (p : QuantLog.Labels a f) (hp : standard a.M < p.val) (i : Fin a.tail.length)
    {z : ℂ} (hz : ‖z‖ ≤ 40*R) :
    ‖(fittedSource a f).A p i.succ z‖ ≤ 4 * (1 / (Saddle.T a.M)^2) := by
  let s := fittedSource a f
  have e := h.widths i.succ (Fin.succ_ne_zero _)
  unfold FiniteSource.amplitude at e
  have b : 2 * (40*R+1) * |s.width i.succ| * (p.val:ℝ) ≤
      4 * exp ((p.val:ℝ)*laterDepth a i/8) := by
    change |s.width i.succ| * (40*R+1) ≤ s.depth i.succ / 4 at e
    have ed : s.depth i.succ = laterDepth a i := depth_later a f i
    rw [ed] at e
    linarith only [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) p.val),
      Real.add_one_le_exp ((p.val:ℝ)*laterDepth a i/8)]
  refine (fitted_A h p i.succ hz).trans ?_
  dsimp only
  rw [depth_later,show (fittedSource a f).frequency p = p.val from rfl]
  refine (mul_le_mul_of_nonneg_right b (exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,show (p.val:ℝ)*laterDepth a i/8 + -(p.val:ℝ)*laterDepth a i/4 =
    -(p.val:ℝ)*laterDepth a i/8 by ring]
  exact mul_le_mul_of_nonneg_left (high_eighth a i p.val hp) (by norm_num)

theorem tail_step_sq (hR : 10^6 ≤ R) (h : (fittedSource a f).Hierarchy (40*R))
    (U : Fields a R) (p : QuantLog.Labels a f) (hp : standard a.M < p.val) :
    ‖∑ j ∈ univ.erase (first a), QuantLog.expected f U j p‖ ≤ 4 * step a.M^2 := by
  have hr : 1 ≤ R := by linarith
  let B := 4 * (1 / (Saddle.T a.M)^2)
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have g (j : Index a) (hj : j ∈ univ.erase (first a)) : ‖QuantLog.expected f U j p‖ ≤ B := by
    haveI := prob a hr j
    have b : ∀ᵐ y ∂laws a R j,
        ‖(fittedSource a f).A p j (FiniteSource.node U.u j y)‖ ≤ B := by
      filter_upwards [support a hr j] with y hy
      have z : ‖FiniteSource.node U.u j y‖ ≤ 40*R := by
        have u := (Coupled.ext_norm (U.u j) y).trans ((norm_le_pi_norm U.u j).trans U.bound)
        exact (norm_add_le _ _).trans (by linarith only [hy,u,hr])
      change Fin (a.tail.length+1) at j
      induction j using Fin.cases with
      | zero => exact ((mem_erase.mp hj).1 rfl).elim
      | succ i => exact high_later_A h p hp i z
    simpa only [QuantLog.expected,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=laws a R j)
        (f:=fun y => (fittedSource a f).A p j (FiniteSource.node U.u j y)) b
  have count : ((univ.erase (first a)).card:ℝ) ≤ Saddle.T a.M := by
    refine le_trans ?_ (gap_blocks a)
    have q := card_le_card (erase_subset (first a) (univ : Finset (Fin (blocks a))))
    rw [card_univ,Fintype.card_fin] at q
    exact Nat.cast_le.mpr q
  refine (norm_sum_le _ _).trans ((sum_le_sum g).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right count (show 0 ≤ B by unfold B;positivity)).trans ?_
  have e : Saddle.T a.M * B = 4*(1/Saddle.T a.M) := by unfold B; field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 1024)
    tp.le).trans (TopKernel.low_scale_rate a)) (by norm_num)

#print axioms tail_step_sq
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
