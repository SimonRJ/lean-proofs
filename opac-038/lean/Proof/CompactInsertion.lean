import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One real insertion on a compact interval

Finite differences give a uniform lower bound for the integral of the
square of a monic product. The argument uses no logarithms, so the
location and multiplicity of the roots need no restrictions.
-/
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Insertion
variable {N d : ℕ}

/-- The k-fold forward difference with step h. -/
def fd (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k+1 => fun t => fd h f k (t+h) - fd h f k t

theorem fd_step (h : ℝ) (f : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    fd h f (k+1) t = fd h f k (t+h) - fd h f k t := rfl

theorem fd_cont (h : ℝ) {f : ℝ → ℝ} (cf : Continuous f) (k : ℕ) :
    Continuous (fd h f k) := by
  induction k with
  | zero => exact cf
  | succ k ih => exact (ih.comp (continuous_id.add continuous_const)).sub ih

theorem fd_linear (h a : ℝ) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    fd h (fun t => (t-a)*f t) (k+1) x =
      (x-a)*fd h f (k+1) x + (k+1:ℝ)*h*fd h f k (x+h) := by
  induction k generalizing x with
  | zero => simp only [fd,Nat.cast_zero];ring
  | succ k ih =>
    rw [fd_step,ih,ih]
    simp only [fd,Nat.cast_succ]
    ring

theorem fd_product (h : ℝ) (y : Fin d → ℝ) (x : ℝ) :
    fd h (fun t => ∏ i, (t-y i)) d x = d.factorial * h^d := by
  induction d generalizing x with
  | zero => simp [fd]
  | succ d ih =>
    simp_rw [Fin.prod_univ_succ]
    rw [fd_linear,fd_step]
    simp only [ih (fun i => y i.succ),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    ring

/-- Integrating a translated square on a nested interval costs no more
    than integrating the original square over [-1,1]. -/
theorem translated {f : ℝ → ℝ} (cf : Continuous f) {z : ℝ} (p : 0 ≤ z) (b : z ≤ 1) :
    (∫ t in (-1:ℝ)..0, f (t+z)^2) ≤ ∫ t in (-1:ℝ)..1, f t^2 := by
  rw [intervalIntegral.integral_comp_add_right (fun t => f t^2) z]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
    (by linarith) (ae_of_all _ fun _ => sq_nonneg _) ((cf.pow 2).intervalIntegrable _ _)

/-- Each difference costs at most four in the integrated squared norm. -/
theorem fd_norm {f : ℝ → ℝ} (cf : Continuous f) {h : ℝ} (p : 0 ≤ h)
    (k : ℕ) (z : ℝ) (pz : 0 ≤ z) (b : z + k*h ≤ 1) :
    (∫ t in (-1:ℝ)..0, fd h f k (t+z)^2) ≤
      4^k * ∫ t in (-1:ℝ)..1, f t^2 := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero,one_mul]
    exact translated cf pz (by simpa using b)
  | succ k ih =>
    rw [Nat.cast_succ] at b
    have a1 := ih (z+h) (by positivity) (by linarith)
    have a2 := ih z pz (by linarith)
    let A (t : ℝ) := fd h f k (t+(z+h))
    let B (t : ℝ) := fd h f k (t+z)
    have ca : Continuous A := (fd_cont h cf k).comp (continuous_id.add continuous_const)
    have cb : Continuous B := (fd_cont h cf k).comp (continuous_id.add continuous_const)
    have lh : Continuous (fun t => fd h f (k+1) (t+z)^2) :=
      ((fd_cont h cf (k+1)).comp (continuous_id.add continuous_const)).pow 2
    have rh : Continuous (fun t => 2*(A t^2 + B t^2)) :=
      continuous_const.mul ((ca.pow 2).add (cb.pow 2))
    have cmp := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (-1:ℝ) ≤ 0)
      (lh.intervalIntegrable _ _) (rh.intervalIntegrable _ _) (fun t _ => by
        rw [fd_step,add_assoc]
        change (A t - B t)^2 ≤ 2*(A t^2+B t^2)
        linarith only [sq_nonneg (A t+B t)])
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      ((ca.pow 2).intervalIntegrable _ _) ((cb.pow 2).intervalIntegrable _ _)] at cmp
    apply cmp.trans
    rw [pow_succ]
    unfold A B
    linarith only [a1,a2]

theorem factorial_lower (pn : 1 ≤ N) (d : ℕ) :
    exp (-(N:ℝ)) ≤ (d.factorial:ℝ) * (1/(N:ℝ))^d := by
  have p : (0:ℝ) < N := by exact_mod_cast pn
  have f : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have a := Real.pow_div_factorial_le_exp (N:ℝ) p.le d
  rw [Real.exp_neg,← one_div,div_pow,one_pow,← mul_div_assoc,mul_one]
  rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
  rw [div_le_iff₀ f] at a
  linarith only [a]

theorem power_cost (dn : d ≤ N) : (4:ℝ)^d ≤ exp (2*(N:ℝ)) := by
  have h : 4 ≤ exp 2 := by linarith only [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply (pow_le_pow_left₀ (by norm_num) h d).trans
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [show (d:ℝ) ≤ N by exact_mod_cast dn]

theorem plain (pn : 1 ≤ N) (dn : d ≤ N) (y : Fin d → ℝ) :
    exp (-4*(N:ℝ)) ≤ ∫ t in Set.Icc (-1:ℝ) 1, (∏ i, (t-y i))^2 := by
  have p : (0:ℝ) < N := by exact_mod_cast pn
  let f (t : ℝ) := ∏ i, (t-y i)
  have cf : Continuous f := continuous_finset_prod _ fun i _ => continuous_id.sub continuous_const
  have b : (0:ℝ)+(d:ℝ)*(1/(N:ℝ)) ≤ 1 := by
    rw [zero_add,← mul_div_assoc,mul_one,div_le_one p]
    exact_mod_cast dn
  have v := fd_norm cf (by positivity : (0:ℝ) ≤ 1/(N:ℝ)) d 0 le_rfl b
  unfold f at v
  simp only [fd_product,intervalIntegral.integral_const,sub_neg_eq_add,zero_add,
    one_smul] at v
  have w := (pow_le_pow_left₀ (exp_pos _).le (factorial_lower pn d) 2).trans v
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by norm_num : (-1:ℝ) ≤ 1)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^d)
  apply le_trans _ w
  apply (mul_le_mul_of_nonneg_right (power_cost dn) (exp_pos _).le).trans
  rw [← exp_add,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith

theorem weighted (pn : 1 ≤ N) (dn : d ≤ N) (y : Fin d → ℝ) :
    exp (-5*(N:ℝ)) ≤ ∫ t in Set.Icc (-1:ℝ) 1,
      exp (-(N:ℝ)*t^2/2)*(∏ i, (t-y i))^2 := by
  let f (t : ℝ) := (∏ i, (t-y i))^2
  have cf : Continuous f :=
    (continuous_finset_prod _ (fun i _ => continuous_id.sub (continuous_const (y:=y i)))).pow 2
  have cg : Continuous (fun t : ℝ => exp (-(N:ℝ)*t^2/2)*f t) :=
    ((continuous_const.mul (continuous_id.pow 2)).div_const _).rexp.mul cf
  have a := mul_le_mul_of_nonneg_left (plain pn dn y) (exp_pos (-(N:ℝ))).le
  rw [← exp_add,show -(N:ℝ)+ -4*N = -5*N by ring,← integral_const_mul] at a
  apply a.trans
  apply setIntegral_mono_on ((continuous_const.mul cf).integrableOn_Icc)
    cg.integrableOn_Icc measurableSet_Icc
  intro t ht
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [exp_le_exp]
  have b : t^2 ≤ 1 := by nlinarith only [ht.1,ht.2]
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

end OPAC038.Insertion
