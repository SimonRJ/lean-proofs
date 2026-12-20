import SliceScale
import SliceBasel
import Mathlib.NumberTheory.ZetaValues

/-!
Discrete calibration for the geometric centre. A finite sum of modes
bounds the error from below. For the upper estimate the mode count
can be chosen arbitrarily large.
-/
noncomputable section
open Real Finset
namespace OPAC038.Tilt.Sweep.ScaleSum
variable {L H : ℕ}

def modes (L H T : ℕ) :=
  ∑ i ∈ range H, ∑ k ∈ range T, wave L ((i:ℝ)+1) k

def penalty (L T : ℕ) := exp (-((T:ℝ)/L))*((L:ℝ)+T)

theorem mode_tail (T : ℕ) (p : 0 < L) (z : 0 < H) :
    modes L H T ≤ partialMean L T ∧
    partialMean L T ≤ modes L H T + (L:ℝ)/H := by
  let F := fun k : ℕ => exp (-((H:ℝ)*(((k:ℝ)+1)/L))) * center (((k:ℝ)+1)/L)
  have e : partialMean L T = modes L H T + ∑ k ∈ range T, F k := by
    rw [modes,Finset.sum_comm,← Finset.sum_add_distrib,partialMean]
    exact sum_congr rfl fun k _ => expand_center (by positivity : 0 < ((k:ℝ)+1)/L) H
  rw [e]
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun k _ =>
      mul_nonneg (exp_pos _).le (center_bounds (by positivity : 0 < ((k:ℝ)+1)/L)).1)
  · apply add_le_add_left
    have u := scaled_geometric (by positivity : (0:ℝ) < H/(L:ℝ)) T
    rw [one_div_div] at u
    apply le_trans _ u
    apply sum_le_sum
    intro k _
    unfold F
    rw [show (H:ℝ)*(((k:ℝ)+1)/L) = H/(L:ℝ)*((k:ℝ)+1) by ring]
    exact mul_le_of_le_one_right (exp_pos _).le (center_bounds (by positivity)).2

theorem mode_upper (T H : ℕ) (p : 0 < L) :
    modes L H T ≤ (L:ℝ)*(π^2/6) := by
  have a := (Compact.Powers.midpoint_tail H hasSum_zeta_two).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_nonneg.mp a) (Nat.cast_nonneg (α:=ℝ) L))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_one_div]
  exact upper (by positivity) (by positivity) T

theorem mean_le (T : ℕ) (p : 0 < L) :
    partialMean L T ≤ (L:ℝ)*(π^2/6) := by
  by_contra! bad
  let b := partialMean L T - (L:ℝ)*(π^2/6)
  have hb : 0 < b := sub_pos.mpr bad
  obtain ⟨H,hH⟩ := exists_nat_gt ((L:ℝ)/b)
  have hp : 0 < (H:ℝ) := lt_trans (by positivity) hH
  have z := (mode_tail T p (by exact_mod_cast hp : 0 < H)).2
  have small : (L:ℝ)/H < b := (div_lt_iff₀ hp).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hb).mp hH)
  unfold b at small
  linarith only [small,z,mode_upper T H p]

theorem rest_bound (T : ℕ) (p : 0 < L) (i : ℕ) :
    rest L ((i:ℝ)+1) T ≤ penalty L T := by
  let h := (i:ℝ)+1
  have pos : 0 < (L:ℝ) := by positivity
  have ph : 1 ≤ h := by unfold h;linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have u : 0 < h := by linarith
  have f := (full_bounds pos u).2.trans
    (div_le_self pos.le (one_le_pow₀ ph : 1 ≤ h^2))
  have r := (ratio_bound pos u).trans (div_le_self pos.le ph)
  have m := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (T:ℝ)/L)
  rw [div_mul_cancel₀ _ pos.ne'] at m
  rw [rest,penalty,← Real.exp_nat_mul]
  apply (mul_le_mul_of_nonneg_left (add_le_add f m) (exp_pos _).le).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [exp_le_exp,mul_neg,neg_le_neg_iff]
  have a := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ph pos.le)
    (Nat.cast_nonneg (α:=ℝ) T)
  simpa only [← mul_div_assoc,mul_one] using a

theorem mean_lower (T H : ℕ) (p : 0 < L) (z : 0 < H) :
    (L:ℝ)*(π^2/6) - partialMean L T ≤
      (L:ℝ)/((H:ℝ)+1/2) + H*(1/(4*(L:ℝ)) + penalty L T) := by
  have b (i : ℕ) (_hi : i ∈ range H) :
      (L:ℝ)*(1/((i:ℝ)+1)^2) ≤ (∑ k ∈ range T, wave L ((i:ℝ)+1) k) +
        (1/(4*(L:ℝ)) + penalty L T) := by
    have a := (full_bounds (by positivity : 0 < (L:ℝ)) (by positivity : 0 < (i:ℝ)+1)).1
    rw [partial_sum (by positivity) (by positivity),mul_one_div]
    linarith only [a,rest_bound T p i]
  have u := sum_le_sum b
  rw [← Finset.mul_sum, Finset.sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at u
  have t := mul_le_mul_of_nonneg_left (Compact.Powers.midpoint_tail H hasSum_zeta_two).2
    (Nat.cast_nonneg (α:=ℝ) L)
  rw [mul_one_div,mul_sub] at t
  have a := (mode_tail T p z).1
  unfold modes at a
  linarith only [u,t,a]

end OPAC038.Tilt.Sweep.ScaleSum
