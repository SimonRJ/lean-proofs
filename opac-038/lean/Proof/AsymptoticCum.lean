import LimitRatio
import NoOnes
import PartitionTail

/-!
# Two elementary comparisons for cumulative partition counts

Telescoping the singleton estimate controls the endpoint. A split of
the first moment at an arbitrary fixed cutoff controls the full sum.
Neither estimate uses partition asymptotics.
-/
noncomputable section
open Topology Filter Real
namespace OPAC038.Limit
open Singletons

private theorem small_of_multiples (a b : ℕ → ℕ)
    (h : ∀ k : ℕ, 0 < k → ∀ᶠ n in atTop, k * a n ≤ 3 * b n) :
    Tendsto (fun n => (a n:ℝ) / (b n:ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact Eventually.of_forall (fun n => hx.trans_le (by positivity))
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (3/ε)
  have pos : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk' : 3 < ε * k := by rwa [div_lt_iff₀ he,mul_comm] at hk
  filter_upwards [h k (by exact_mod_cast pos)] with n hn
  by_cases hb : b n = 0
  · simpa [hb] using he
  have bn : 0 < (b n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
  have m : (k:ℝ) * a n ≤ 3 * b n := by exact_mod_cast hn
  rw [div_lt_iff₀ bn]
  apply lt_of_mul_lt_mul_left _ pos.le
  exact m.trans_lt (by rw [← mul_assoc,mul_comm (k:ℝ)]; exact mul_lt_mul_of_pos_right hk' bn)

theorem cum_ge_index (n : ℕ) : n+1 ≤ Moment.cum n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    have h : 1 ≤ p (n+1) := Moment.p_mono (a:=0) (Nat.zero_le _)
    rw [Moment.cum_step]
    omega

/-- Summing the eventual one-step singleton estimate has a fixed endpoint cost. -/
theorem endpoint_bound (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n in atTop, k * p n ≤ 2 * Moment.cum n := by
  obtain ⟨B,hB⟩ := NoOnes.eventual k hk
  have telescopes (n : ℕ) (hn : B ≤ n) : k * p n ≤ k * p B + Moment.cum n := by
    induction n,hn using Nat.le_induction with
    | base => exact Nat.le_add_right _ _
    | succ n hn ih =>
      have step := hB (n+1) (by omega)
      rw [Nat.add_sub_cancel] at step
      rw [Moment.cum_step]
      omega
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop (k*p B)] with n hn h
  have u := telescopes n hn
  have v := cum_ge_index n
  omega

theorem p_cum_small :
    Tendsto (fun n : ℕ => (p n:ℝ) / (Moment.cum n:ℝ)) atTop (𝓝 0) := by
  apply small_of_multiples p Moment.cum
  intro k hk
  filter_upwards [endpoint_bound k hk] with n hn
  omega

/-- Split the distances j at k. Below k use p(n-j) ≤ p(n), and
above k use k p(n-j) ≤ j p(n-j). -/
theorem cutoff_bound (n k : ℕ) :
    k * Moment.cum n ≤ k * (k+1) * p n + Moment.S n := by
  have aux (m : ℕ) :
      k * total m (fun j => p (n-j)) ≤
      k * min m k * p n + total m (fun j => j * p (n-j)) := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      rw [total,total,mul_add]
      by_cases h : m+1 ≤ k
      · rw [min_eq_left (show m ≤ k by omega)] at ih
        rw [min_eq_left h,mul_add k m 1,mul_one,add_mul]
        have step := Nat.mul_le_mul_left k (Moment.p_mono (Nat.sub_le n (m+1)))
        omega
      · rw [min_eq_right (show k ≤ m by omega)] at ih
        rw [min_eq_right (show k ≤ m+1 by omega)]
        have step := Nat.mul_le_mul_right (p (n-(m+1))) (show k ≤ m+1 by omega)
        omega
  have e := aux n
  have b := Nat.mul_le_mul_right (p n) (Nat.mul_le_mul_left k (min_le_right n k))
  rw [Moment.cum,Moment.S,mul_add,mul_add k k 1,mul_one,add_mul]
  omega

theorem cumulative_bound (k : ℕ) :
    ∀ᶠ n in atTop, k * Moment.cum n ≤ 3 * (n * p n) := by
  filter_upwards [eventually_ge_atTop PartitionTail.slack,
    eventually_ge_atTop (k*(k+1))] with n hn hk
  have m := (PartitionTail.moment_bounds n).1
  rw [mul_assoc,add_mul] at m
  have s := Nat.mul_le_mul_right (p n) hn
  have t := Nat.mul_le_mul_right (p n) hk
  have u := cutoff_bound n k
  omega

theorem cum_np_small :
    Tendsto (fun n : ℕ => (Moment.cum n:ℝ) / ((n:ℝ) * p n)) atTop (𝓝 0) := by
  simpa only [Nat.cast_mul] using small_of_multiples Moment.cum (fun n => n * p n)
    (fun k _ => cumulative_bound k)

#print axioms p_cum_small
#print axioms cum_np_small

end OPAC038.Limit
