import SelectedMoments
/-! Uniform high-frequency moments from the prefix tests and the
support test alone. The integer scale is independent of the degree. -/
noncomputable section
open Finset Real
namespace OPAC038.Tilt.AllMoment
open Singletons Moments
variable {ι : Type} [Fintype ι] {L N n K : ℕ} {a : ι → Fin N → ℝ} {f : ℕ → ℕ}

theorem slack_one (ι : Type) [Fintype ι] (N : ℕ) : 1 ≤ slack ι N := by
  have z : 0 ≤ budget (Index ι N) := log_nonneg (by
    have : (0:ℝ) ≤ Fintype.card (Index ι N) := by positivity
    linarith)
  unfold slack
  linarith

theorem enough (budget : (2+slack ι N)^9 ≤ (L:ℝ)) :
    128 ≤ L ∧ (slack ι N)^2 ≤ ((L / 128 : ℕ):ℝ) := by
  let s := slack ι N
  have a : 1 ≤ s := slack_one ι N
  have b : (3:ℝ) ≤ 2+s := by linarith
  have c := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) b 7
  have d : s^2 ≤ (2+s)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h : 256*s^2 ≤ (L:ℝ) := calc
    _ ≤ (2+s)^7 * (2+s)^2 := mul_le_mul (by linarith only [c]) d (sq_nonneg _) (by positivity)
    _ = (2+s)^9 := by ring
    _ ≤ _ := budget
  have w : (1:ℝ) ≤ s^2 := one_le_pow₀ a
  have o : (L:ℝ) < ((L/128:ℕ):ℝ)*128 + 128 := by
    exact_mod_cast (by omega : L < (L/128)*128+128)
  exact ⟨by exact_mod_cast (by linarith only [w,h] : (128:ℝ) ≤ L),by
    change s^2 ≤ _
    linarith only [o,h,w]⟩

theorem empirical_error (pass : passes L (family a) f) (hL : 0 < L)
    {j : ℕ} (jp : 0 < j) (hj : j ≤ N) (m : ℕ) :
    |empirical m j f - expected m j L| ≤
      2*(j:ℝ)^m*((L:ℝ)*√(j:ℝ)*slack ι N) := by
  let E := (L:ℝ)*√(j:ℝ)*slack ι N
  have sp : 0 ≤ slack ι N := zero_le_one.trans (slack_one ι N)
  have ep : 0 ≤ E := by unfold E; positivity
  have e (r : ℕ) (hr : r ≤ j) :
      |∑ i ∈ range r, diff L f i| ≤ E := by
    by_cases t : r = 0
    · simpa [t] using ep
    have u := prefix_pass hL pass (by omega : 0 < r) (hr.trans hj)
    rw [weight_eq,partialMean,mul_sum,← sum_sub_distrib] at u
    exact u.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast hr)) (by positivity)) sp)
  let c := fun i : ℕ => ((i:ℝ)+1)^m
  have mon : Monotone c := by
    intro i k h
    exact pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (i:ℝ)+1)
      (show (i:ℝ)+1 ≤ (k:ℝ)+1 by exact_mod_cast Nat.add_le_add_right h 1) m
  have b := Moments.abel c (diff L f) mon (fun i => by unfold c; positivity) ep e
  have z : c (j-1) = (j:ℝ)^m := by
    unfold c
    rw [Nat.cast_sub jp,Nat.cast_one, sub_add_cancel]
  rw [z] at b
  unfold empirical expected
  rw [← sum_sub_distrib]
  simp only [c,diff,mul_sub,← mul_assoc,E] at b
  simp only [pow_succ,← mul_assoc]
  exact b

theorem absorb (budget : (2+slack ι N)^9 ≤ (L:ℝ)) {j : ℕ}
    (hj : (j:ℝ) ≤ L * (2+slack ι N)) {m : ℕ} (hm : m ≤ 3) :
    2*(j:ℝ)^m*((L:ℝ)*√(j:ℝ)*slack ι N) ≤ 2*(L:ℝ)^(m+2) := by
  let s := slack ι N
  have a : 1 ≤ s := slack_one ι N
  have b : 1 ≤ 2+s := by linarith
  have small : (2+s)^(2*m+1) * s^2 ≤ (L:ℝ) := calc
    _ ≤ (2+s)^(2*m+1) * (2+s)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)
    _ ≤ (2+s)^9 := by rw [← pow_add];exact pow_le_pow_right₀ b (by omega)
    _ ≤ _ := budget
  have key : (j:ℝ)^m*√(j:ℝ)*s ≤ (L:ℝ)^(m+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = (j:ℝ)^(2*m+1)*s^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm m,pow_succ (j:ℝ) (2*m)]
      _ ≤ ((L:ℝ)*(2+s))^(2*m+1)*s^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj _) (sq_nonneg _)
      _ = (L:ℝ)^(2*m+1)*((2+s)^(2*m+1)*s^2) := by rw [mul_pow,mul_assoc]
      _ ≤ (L:ℝ)^(2*m+1)*L := mul_le_mul_of_nonneg_left small (by positivity)
      _ = _ := by rw [← pow_succ,← pow_mul];congr 1;omega
  convert mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 2*(L:ℝ)) using 1 <;>
    (try unfold s) <;> ring

#print axioms empirical_error
#print axioms absorb
end OPAC038.Tilt.AllMoment
