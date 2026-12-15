import LimitRatio
import Euler

/-!
# Abel summation and the exact asymptotic first partition moment
A uniform additive error for all partial sums only contributes a multiple
of p(n) after convolution. Dividing by n p(n) removes that contribution.
-/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.Limit
open Singletons Moment

theorem abel_real (f g w : ℕ → ℕ) (a b C : ℝ)
    (h : ∀ j, a * (total j f : ℝ) ≤ b * total j g + C)
    (dec : ∀ i, w (i+1) ≤ w i) (m : ℕ) :
    a * (total m (fun j => f j * w j) : ℝ) ≤
      b * (total m (fun j => g j * w j) : ℝ) + C * w 0 := by
  have aux (n : ℕ) :
      a * (total n (fun j => f j * w j) : ℝ) -
        b * (total n (fun j => g j * w j) : ℝ) ≤
      C * w 0 + (a * total n f - b * total n g - C) * w n := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      have t : (a * total n f - b * total n g - C) * (w n : ℝ) ≤
          (a * total n f - b * total n g - C) * (w (n+1) : ℝ) :=
        mul_le_mul_of_nonpos_left (by exact_mod_cast dec n) (by linarith only [h n])
      simp only [total,Nat.cast_add,Nat.cast_mul]
      linarith only [ih,t]
  have t : (a * total m f - b * total m g - C) * (w m : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [h m]) (Nat.cast_nonneg _)
  linarith only [aux m,t]

theorem prefix_cap (F G : ℕ → ℝ) (he : ∀ᶠ m in atTop, F m ≤ G m) :
    ∃ C : ℝ, ∀ m, F m ≤ G m + C := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 he
  refine ⟨∑ i ∈ range M, |F i - G i|,?_⟩
  intro m
  by_cases h : m < M
  · have e := single_le_sum (f:=fun i => |F i - G i|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr h)
    linarith only [e,le_abs_self (F m - G m)]
  · exact (hM _ (by omega)).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))

theorem abel_eventually (f g : ℕ → ℕ) (a b : ℝ)
    (he : ∀ᶠ m in atTop, a * (total m f : ℝ) ≤ b * (total m g : ℝ))
    {ε : ℝ} (heps : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, a * (total n (fun j => f j * p (n-j)) : ℝ) <
      b * (total n (fun j => g j * p (n-j)) : ℝ) + ε * ((n:ℝ) * p n) := by
  obtain ⟨C,hC⟩ := prefix_cap _ _ he
  have ev : ∀ᶠ n : ℕ in atTop, C/ε < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [ev,eventually_ge_atTop 3] with n hn h3
  have hp : 0 < (p n : ℝ) := by
    have p' := SignRow.sign_lt_half n h3
    exact_mod_cast (show 0 < p n by omega)
  have h := abel_real f g (fun i => p (n-i)) a b C hC
    (fun i => p_mono (by omega)) n
  refine h.trans_lt (add_lt_add_of_le_of_lt le_rfl ?_)
  rw [← mul_assoc ε, mul_comm ε]
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀ heps).mp hn) hp

theorem tri_positive (n : ℕ) (hn : 0 < n) : 0 < (tri n : ℝ) := by
  have a := tri_eq n
  have b : 0 < n * (n+1) := Nat.mul_pos hn (Nat.succ_pos _)
  exact_mod_cast (show 0 < tri n by omega)

/-- The only analytic input is the mean order of the divisor sum.
    No asymptotic formula for the partition function enters this step. -/
theorem moment_ratio
    (hd : Tendsto (fun n : ℕ => (total n Moment.sigma : ℝ) / Moment.tri n)
      atTop (𝓝 (alpha ^ 2))) :
    Tendsto (fun n : ℕ => (Moment.S n:ℝ) / ((n:ℝ) * Singletons.p n))
      atTop (𝓝 ((alpha ^ 2)⁻¹)) := by
  have pa : 0 < alpha ^ 2 := by unfold alpha; positivity
  have pn (n : ℕ) (h3 : 3 ≤ n) : 0 < (n:ℝ) * p n := by
    have p' := SignRow.sign_lt_half n h3
    exact mul_pos (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast (show 0 < p n by omega))
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨c,xc,ca⟩ := exists_between hx
    have cp : c * alpha ^ 2 < 1 := by
      rw [← one_div] at ca
      exact (lt_div_iff₀ pa).mp ca
    have he : ∀ᶠ m : ℕ in atTop, c * (total m sigma : ℝ) ≤ 1 * (tri m : ℝ) := by
      filter_upwards [(hd.const_mul c).eventually (gt_mem_nhds cp),
        eventually_gt_atTop 0] with m hm hm0
      change c * ((total m sigma : ℝ) / tri m) < 1 at hm
      rw [← mul_div_assoc] at hm
      exact ((div_lt_iff₀ (tri_positive m hm0)).mp hm).le
    have e := abel_eventually sigma (fun j => j) c 1 he (sub_pos.mpr xc)
    filter_upwards [e,eventually_ge_atTop 3] with n h h3
    rw [← Euler.euler,Nat.cast_mul,one_mul] at h
    rw [lt_div_iff₀ (pn n h3)]
    unfold S
    linarith only [h]
  · intro x hx
    obtain ⟨c,ac,cx⟩ := exists_between hx
    have cp : 1 < c * alpha ^ 2 := by
      rw [← one_div] at ac
      exact (div_lt_iff₀ pa).mp ac
    have he : ∀ᶠ m : ℕ in atTop, 1 * (tri m : ℝ) ≤ c * (total m sigma : ℝ) := by
      filter_upwards [(hd.const_mul c).eventually (lt_mem_nhds cp),
        eventually_gt_atTop 0] with m hm hm0
      change 1 < c * ((total m sigma : ℝ) / tri m) at hm
      rw [← mul_div_assoc] at hm
      exact ((lt_div_iff₀ (tri_positive m hm0)).mp hm).le
    have e := abel_eventually (fun j => j) sigma 1 c he (sub_pos.mpr cx)
    filter_upwards [e,eventually_ge_atTop 3] with n h h3
    rw [← Euler.euler,Nat.cast_mul,one_mul] at h
    rw [div_lt_iff₀ (pn n h3)]
    unfold S
    linarith only [h]

#print axioms abel_real
#print axioms abel_eventually
#print axioms moment_ratio
end OPAC038.Limit
