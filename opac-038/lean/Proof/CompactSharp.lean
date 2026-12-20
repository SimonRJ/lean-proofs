import CompactInsertion

/-!
# A sharper insertion bound when d < N

Use step 2/N and keep a starting interval of that same length.
All d translates still fit in the unit box. Squaring the difference
then supplies a factor of 4^d that pays exactly for the difference
operator. The Gaussian and interval width cost at most exp(N) together.
-/

noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Insertion
variable {N d : ℕ}

/-- Integrating a translated square on a nested interval costs no more
    than integrating the original square over [-1,1]. -/
theorem translated_part {f : ℝ → ℝ} (cf : Continuous f) {a z : ℝ}
    (pa : -1 ≤ a) (p : 0 ≤ z) (b : a+z ≤ 1) :
    (∫ t in (-1:ℝ)..a, f (t+z)^2) ≤ ∫ t in (-1:ℝ)..1, f t^2 := by
  rw [intervalIntegral.integral_comp_add_right (fun t => f t^2) z]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
    (by linarith) (ae_of_all _ fun _ => sq_nonneg _) ((cf.pow 2).intervalIntegrable _ _)

/-- Each difference costs at most four in the integrated squared norm. -/
theorem fd_part {f : ℝ → ℝ} (cf : Continuous f) {h a : ℝ} (pa : -1 ≤ a) (p : 0 ≤ h)
    (k : ℕ) (z : ℝ) (pz : 0 ≤ z) (b : a + z + k*h ≤ 1) :
    (∫ t in (-1:ℝ)..a, fd h f k (t+z)^2) ≤
      4^k * ∫ t in (-1:ℝ)..1, f t^2 := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero,one_mul]
    exact translated_part cf pa pz (by simpa using b)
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
    have cmp := intervalIntegral.integral_mono_on (μ:=volume) pa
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


theorem width_lower (pn : 1 ≤ N) : exp (-(N:ℝ)/2) ≤ 2/(N:ℝ) := by
  have p : (0:ℝ) < N := by exact_mod_cast pn
  rw [neg_div,Real.exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) p]
  linarith only [add_one_le_exp ((N:ℝ)/2)]

theorem packed (dn : d < N) (y : Fin d → ℝ) :
    2/(N:ℝ) * exp (-2*(N:ℝ)) ≤ ∫ t in Set.Icc (-1:ℝ) 1, (∏ i, (t-y i))^2 := by
  have pn : 1 ≤ N := by omega
  have p : (0:ℝ) < N := by exact_mod_cast pn
  let f (t : ℝ) := ∏ i, (t-y i)
  have cf : Continuous f := continuous_finset_prod _ fun i _ => continuous_id.sub continuous_const
  have v : (d:ℝ)+1 ≤ N := by exact_mod_cast (show d+1 ≤ N from dn)
  have w : ((d:ℝ)+1)*(2/(N:ℝ)) ≤ 2 := by
    rw [← mul_div_assoc,div_le_iff₀ p]
    linarith only [v]
  have ph : (0:ℝ) ≤ 2/(N:ℝ) := by positivity
  have q := fd_part cf (by linarith only [ph] : (-1:ℝ) ≤ -1+2/(N:ℝ)) ph d 0 le_rfl
    (by linarith only [w])
  unfold f at q
  simp only [fd_product,intervalIntegral.integral_const,
    show (-1:ℝ)+2/(N:ℝ) - -1 = 2/(N:ℝ) by ring,smul_eq_mul] at q
  have v2 := pow_le_pow_left₀ (exp_pos _).le (factorial_lower pn d) 2
  rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*-(N:ℝ) = -2*(N:ℝ) by push_cast;ring] at v2
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^d)
  apply le_trans _ q
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ph
  apply (mul_le_mul_of_nonneg_left v2 (by positivity : 0 ≤ (4:ℝ)^d)).trans
  apply le_of_eq
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,Nat.mul_comm 2 d,pow_mul,← mul_pow,
    show 2/(N:ℝ) = 2*(1/(N:ℝ)) by ring,mul_pow]
  ring

theorem sharp (dn : d < N) (y : Fin d → ℝ) :
    exp (-3*(N:ℝ)) ≤ ∫ t in Set.Icc (-1:ℝ) 1,
      exp (-(N:ℝ)*t^2/2)*(∏ i, (t-y i))^2 := by
  let f (t : ℝ) := (∏ i, (t-y i))^2
  have cf : Continuous f :=
    (continuous_finset_prod _ (fun i _ => continuous_id.sub (continuous_const (y:=y i)))).pow 2
  have cg : Continuous (fun t : ℝ => exp (-(N:ℝ)*t^2/2)*f t) :=
    ((continuous_const.mul (continuous_id.pow 2)).div_const _).rexp.mul cf
  have z := (mul_le_mul_of_nonneg_right (width_lower (N:=N) (by omega))
    (exp_pos _).le).trans (packed dn y)
  have a := mul_le_mul_of_nonneg_left z (exp_pos (-(N:ℝ)/2)).le
  rw [← exp_add,← exp_add,show -(N:ℝ)/2 + (-(N:ℝ)/2 + -2*N) = -3*N by ring,
    ← integral_const_mul] at a
  apply a.trans
  apply setIntegral_mono_on ((continuous_const.mul cf).integrableOn_Icc)
    cg.integrableOn_Icc measurableSet_Icc
  intro t ht
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [exp_le_exp]
  have b : t^2 ≤ 1 := by nlinarith only [ht.1,ht.2]
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) N)]

end OPAC038.Insertion
