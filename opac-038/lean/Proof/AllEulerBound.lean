import FixedPointLimit
import Concentration
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! An explicit lower bound for the normalizer of the truncated product,
uniform in the number of coordinates. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree
open Singletons
variable {N L n : ℕ}

theorem geom (N : ℕ) {u : ℝ} (hu : 0 < u) :
    (∑ i : Fin N, exp (-u*((i.val:ℝ)+1))) ≤ 1/u := by
  have line (i : Fin N) :
      u*exp (-u*((i.val:ℝ)+1)) ≤ atom u i := by
    have t := mul_le_mul_of_nonneg_right (add_one_le_exp u)
      (exp_pos (-u*((i.val:ℝ)+1))).le
    rw [← Real.exp_add,show u + -u*((i.val:ℝ)+1) = -u*i.val by ring] at t
    rw [atom,sub_mul,one_mul,← Real.exp_add,show -u + -u*(i.val:ℝ) = -u*((i.val:ℝ)+1) by ring]
    linarith only [t]
  rw [le_div_iff₀ hu,mul_comm,mul_sum]
  exact (sum_le_sum (fun i _ => line i)).trans ((atom_mass u N).trans_le
    (sub_le_self _ (exp_pos _).le))

theorem kernel (L N j : ℕ) (hl : 0 < L) :
    (∑ i : Fin N, exp (-freq L i)^(j+1) / ((j:ℝ)+1)) ≤
      (L:ℝ) * (1/((j:ℝ)+1)^2) := by
  let u := ((j:ℝ)+1)/L
  have h : 0 < u := by unfold u; positivity
  have e (i : Fin N) : exp (-freq L i)^(j+1) = exp (-u*((i.val:ℝ)+1)) := by
    rw [← Real.exp_nat_mul]; congr 1
    unfold u freq part
    push_cast
    ring
  simp_rw [e]
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right (geom N h) (by positivity : (0:ℝ) ≤ j+1)).trans_eq ?_
  unfold u
  rw [one_div_div]
  field_simp
  exact Or.inl (sq _)

theorem Z_lower (N : ℕ) (hl : 0 < L) :
    exp (-(Limit.alpha^2 * L)) ≤ Z L N := by
  have b : HasSum (fun i : ℕ => (1:ℝ)/((i:ℝ)+1)^2) (π^2/6) := by
    simpa only [Nat.cast_add,Nat.cast_one,sum_range_one,Nat.cast_zero,
      zero_pow (by decide : 2 ≠ 0),div_zero,sub_zero] using
      (hasSum_nat_add_iff' (f:=fun i : ℕ => (1:ℝ)/(i:ℝ)^2) 1).mpr hasSum_zeta_two
  have lt (i : Fin N) : exp (-freq L i) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (freq_pos hl i))
  have p (i : Fin N) : 0 < 1-exp (-freq L i) := sub_pos.mpr (lt i)
  have d := hasSum_sum (s:=univ) (f:=fun i : Fin N => fun j : ℕ =>
      exp (-freq L i)^(j+1) / ((j:ℝ)+1))
    (a:=fun i => -Real.log (1-exp (-freq L i))) (fun i _ =>
        Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos (exp_pos _)];exact lt i))
  have z := hasSum_le (kernel L N · hl) d (b.mul_left (L:ℝ))
  rw [sum_neg_distrib] at z
  unfold Z
  rw [← Real.le_log_iff_exp_le (prod_pos (fun i _ => p i)),Real.log_prod _ _ (fun i _ => (p i).ne'),
    Limit.alpha,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  linarith

#print axioms Z_lower
end OPAC038.Tilt.ExactDegree
