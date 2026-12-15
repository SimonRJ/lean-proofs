import JointSelection

/-! A larger exponential moment of the same centred geometric variable.
For nonnegative arguments, apply the second-order exponential estimate
at half the argument and square. This preserves the original test budgets. -/
noncomputable section
open Finset Real
namespace OPAC038.Tilt.Tail
variable {N L : ℕ}


theorem envelope {t : ℝ} (ht : |t| ≤ 9/16) :
    exp (-t) ≤ exp (16/9*t^2) * (1-t) := by
  have m := (abs_le.mp ht).2
  have a := mul_le_mul_of_nonneg_right (add_one_le_exp (16/9*t^2))
    (by linarith : 0 ≤ 1-t)
  rcases le_total t 0 with h|h
  · have z := abs_le.mp (abs_exp_sub_one_sub_id_le
      (by rw [abs_neg]; linarith : |-t| ≤ 1))
    linarith only [z.2,a,mul_nonneg (by linarith only [h] : 0 ≤ 7-16*t) (sq_nonneg t)]
  have z := abs_le.mp (abs_exp_sub_one_sub_id_le
    (by rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith : |-t/2| ≤ 1))
  have q := pow_le_pow_left₀ (exp_pos _).le
    (show exp (-t/2) ≤ 1-t/2+t^2/4 by linarith only [z.2]) 2
  rw [sq (exp _),← exp_add,show -t/2 + -t/2 = -t by ring] at q
  have w : exp (-t) ≤ 1-t+3/4*t^2 := by
    linarith only [q,mul_nonneg (show 0 ≤ 4-t by linarith only [m]) (pow_nonneg h 3)]
  linarith only [w,a,mul_nonneg (by linarith only [m] : 0 ≤ 16/9*(1-t)-3/4) (sq_nonneg t)]

theorem kernel {u t : ℝ} (hu : 0 < u) (ht : |t| ≤ 9/16) :
    (1-exp (-u)) * exp (-t*center u) ≤ exp (16/9*t^2) * (1-exp (-(1-t)*u)) := by
  have h := mul_le_mul_of_nonneg_left (tangent hu (show t<1 by linarith [(abs_le.mp ht).2]))
    (exp_pos (16/9*t^2)).le
  have a := mul_le_mul_of_nonneg_right (envelope ht)
    (mul_nonneg (exp_pos (t*(1-center u))).le
      (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith : -u ≤ 0))))
  rw [show -t*center u = -t+t*(1-center u) by ring,exp_add]
  linarith only [a,h]

theorem mgf {u t : ℝ} (m : ℕ) (hu : 0 < u) (ht : |t| ≤ 9/16) :
    ∑ j : Fin m, atom u j * exp (t * fluct u j) ≤ exp (16/9*t^2) := by
  let v := (1-t)*u
  have hv : 0 < v := mul_pos (by linarith [(abs_le.mp ht).2]) hu
  have each (j : Fin m) : atom u j * exp (t * fluct u j) ≤ exp (16/9*t^2) * atom v j := by
    unfold atom fluct
    rw [mul_assoc,← exp_add,show -u*(j:ℝ) + t*(u*j - center u) =
      -t*center u + -v*j by dsimp [v]; ring,exp_add,← mul_assoc,← mul_assoc]
    have d := kernel hu ht
    rw [neg_mul (1-t)] at d
    exact mul_le_mul_of_nonneg_right d (exp_pos _).le
  refine (Finset.sum_le_sum (fun j _ => each j)).trans ?_
  rw [← Finset.mul_sum,atom_mass]
  exact mul_le_of_le_one_right (exp_pos _).le (sub_le_self _ (exp_pos _).le)


#print axioms envelope
#print axioms mgf
end OPAC038.Tilt.Tail
