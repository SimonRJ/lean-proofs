import AllFlexMomentBase
import AllSharp
import AllAngleBag

/-! The exact-degree family has more tests than the fixed-scale family.
The logarithmic cost still fits in the available mass at every scale. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree
open Chord

theorem flex_log {n : ℕ} (hn : 0 < n) (σ : ScaleData) (d : ℕ)
    (e : σ.scale d = lengthScale n) :
    3*log (n:ℝ) ≤ factor d := by
  have a : (lengthScale n:ℝ) ≤ (2:ℝ)^(8*d+d/100) := by
    rw [← e]
    exact_mod_cast σ.high d
  have b : √(n:ℝ) ≤ 2*(2:ℝ)^(8*d+d/100) := by linarith only [length_lower n,a]
  have c := Real.log_le_log (by positivity) b
  rw [Real.log_sqrt (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow] at c
  have l : log 2 ≤ 7/8 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < √(2:ℝ) by positivity)
    rw [Real.log_sqrt (by norm_num)] at h
    have v : √(2:ℝ) ≤ 23/16 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [h,v]
  have t : ((8*d+d/100:ℕ):ℝ) ≤ 9*(d:ℝ) := by
    exact_mod_cast (show 8*d+d/100 ≤ 9*d by omega)
  have u := mul_le_mul t l (Real.log_nonneg (by norm_num)) (by positivity)
  unfold factor
  linarith only [l,c,u,Nat.cast_nonneg (α:=ℝ) d]

theorem flex_budget :
    ∀ᶠ n : ℕ in atTop, ∀ (σ : ScaleData) (d : ℕ), σ.scale d = lengthScale n →
    3*log (n:ℝ) ≤ factor d ∧ 2*budget (Index (Family n) n) ≤ (2:ℝ)^d*amp^2 := by
  have tl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tests_budget,tl.eventually (eventually_ge_atTop (10^12:ℝ)),
    eventually_gt_atTop (0:ℕ)] with n b g hn
  intro σ d e
  have h := flex_log hn σ d e
  refine ⟨h,?_⟩
  change 10^12 ≤ log (n:ℝ) at g
  unfold factor at h
  have hd : 64 ≤ d := by
    exact_mod_cast (show (64:ℝ) ≤ d by linarith only [h,g])
  have v : (82+48*(d:ℝ))^2 ≤ (2:ℝ)^d := by
    exact_mod_cast Tilt.Moments.factor_square hd
  have c : (10:ℝ)^12 ≤ 82+48*(d:ℝ) := by linarith only [h,g]
  have p := mul_le_mul_of_nonneg_right c (by positivity : (0:ℝ) ≤ 82+48*(d:ℝ))
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) Tilt.amp_floor 2)
    (by positivity : (0:ℝ) ≤ 2^d)
  linarith only [b,h,g,p,v,q]

theorem flex_angular :
    ∀ᶠ n : ℕ in atTop, ∀ (σ : ScaleData) (d : ℕ), σ.scale d = lengthScale n →
    ∀ f, rejected n f = false → ∀ (z : Chord.Circle) (s : ℕ), 2^d ≤ s → s ≤ σ.scale d →
    amp*σ.scale d*(level s z.val)^2 ≤ 131072 *
      ∑ k ∈ Finset.Ico (2*s) (4*s), (f k:ℝ)*(D z.val k)^2 := by
  filter_upwards [flex_budget,length_room] with n b room
  intro σ d e f ok z s lo hi
  rw [e] at hi ⊢
  have hs : 0 < s := lt_of_lt_of_le (by positivity) lo
  have enough := (b σ d e).2.trans (mul_le_mul_of_nonneg_right
    (show (2:ℝ)^d ≤ s by exact_mod_cast lo) (sq_nonneg amp))
  obtain ⟨j,hj,hb,hc⟩ := detect z s hi
  have t := bag_mass_padded (hs.trans_le hi) room j f (clean f ok).2 (chord_cover n) hb enough
  have sub : bag (lengthScale n) j ⊆ Finset.Ico (2*s) (4*s) := by
    intro k hk
    rw [← hj]
    exact mem_Ico.mpr (bag_mem _ _ hk)
  have step : (∑ k ∈ bag (lengthScale n) j, (k:ℝ)*f k)*(level s z.val)^2 ≤
      (4*(s:ℝ)*128^2) * ∑ k ∈ Finset.Ico (2*s) (4*s), (f k:ℝ)*(D z.val k)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)) (by positivity))
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have q : (k:ℝ) ≤ 4*s := by exact_mod_cast (mem_Ico.mp (sub hk)).2.le
    have u : 0 ≤ level s z.val := le_min zero_le_one (by positivity)
    have v := pow_le_pow_left₀ u
      (show level s z.val ≤ 128 * D z.val k by linarith only [hc k hk]) 2
    have a := mul_le_mul q v (sq_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ)≤f k)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<s)
  linarith only [step,mul_le_mul_of_nonneg_right t (sq_nonneg (level s z.val))]

#print axioms flex_budget
#print axioms flex_angular
end OPAC038.Tilt.ExactDegree
