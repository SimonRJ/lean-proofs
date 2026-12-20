import LimitRatio
/-!
# A discrete slope argument for the local scale of the partition counts
The ratio of successive differences of S(n+1)^2 and n cum(n)^2 is
controlled entirely by Euler's first moment and two endpoint estimates.
-/
noncomputable section
open Topology Filter Real
namespace OPAC038.Limit
open Moment Singletons

theorem slope_ratio (a b : ℕ → ℝ) (l : ℝ)
    (inc : ∀ n, b n < b (n+1)) (grow : Tendsto b atTop atTop)
    (h : Tendsto (fun n => (a (n+1)-a n)/(b (n+1)-b n)) atTop (𝓝 l)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 l) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h (ε/2) (by positivity))
  let C := |a N-l*b N| - ε/2*b N
  have bound (n : ℕ) (u : N ≤ n) : |a n-l*b n| ≤ C + ε/2*b n := by
    induction n, u using Nat.le_induction with
    | base => unfold C; linarith
    | succ n hle ih =>
      have v := hN n hle
      rw [Real.dist_eq,div_sub' (sub_pos.mpr (inc n)).ne',abs_div,
        abs_of_pos (sub_pos.mpr (inc n)),div_lt_iff₀ (sub_pos.mpr (inc n))] at v
      have z := abs_add_le (a n-l*b n) (a (n+1)-a n - (b (n+1)-b n)*l)
      rw [show a n-l*b n+(a (n+1)-a n-(b (n+1)-b n)*l) = a (n+1)-l*b (n+1) by ring] at z
      linarith only [v,z,ih]
  filter_upwards [eventually_ge_atTop N,grow.eventually (eventually_gt_atTop (0:ℝ)),
    grow.eventually (eventually_gt_atTop (C/(ε/2)))] with n hn hp hm
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<ε/2)] at hm
  rw [Real.dist_eq,div_sub' hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp,mul_comm (b n) l]
  linarith only [bound n hn,hm]

def countP (n : ℕ) : ℝ := p n
def cumP (n : ℕ) : ℝ := cum n
def firstP (n : ℕ) : ℝ := S n
def topP (n : ℕ) := (firstP n + cumP n)^2
def baseP (n : ℕ) := (n:ℝ) * cumP n ^ 2

theorem one_p (n : ℕ) : 1 ≤ countP n := by
  have h : 1 ≤ p n := le_trans (show 1 ≤ p 0 by decide) (p_mono (Nat.zero_le _))
  unfold countP;exact_mod_cast h

theorem one_cum (n : ℕ) : 1 ≤ cumP n := by
  apply (one_p n).trans
  unfold countP cumP cum
  exact_mod_cast Nat.le_add_right _ _

theorem cum_add (n : ℕ) : cumP (n+1) = cumP n + countP (n+1) := by
  simp [cumP,countP,cum_step,add_comm]

theorem first_add (n : ℕ) : firstP (n+1) = firstP n + cumP n := by
  simp [firstP,cumP,S_step]

theorem base_inc (n : ℕ) : baseP n < baseP (n+1) := by
  have hp := one_p (n+1)
  have h := one_cum n
  have a : cumP n ^ 2 ≤ cumP (n+1) ^ 2 := by rw [cum_add]; nlinarith
  unfold baseP
  push_cast
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : (n:ℝ)<n+1)
    (pow_pos (by linarith : 0 < cumP n) 2)) (by gcongr)

theorem base_grow : Tendsto baseP atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (one_cum n))

def rate (n : ℕ) :=
  (2*(firstP n / (n * countP n)) + cumP n / (n * countP n)) /
    (2 - countP n / cumP n + cumP n / (n * countP n)*(1-countP n / cumP n)^2)

theorem rate_eq (n : ℕ) :
    (topP (n+1) - topP n) / (baseP (n+1) - baseP n) = rate (n+1) := by
  have pc : 0 < cumP (n+1) := lt_of_lt_of_le zero_lt_one (one_cum _)
  have pp : 0 < countP (n+1) := lt_of_lt_of_le zero_lt_one (one_p _)
  have pn : 0 < ((n+1 : ℕ):ℝ) := by positivity
  have u : topP (n+1) - topP n =
      ((n+1:ℕ):ℝ) * countP (n+1)*cumP (n+1) *
      (2*(firstP (n+1) / (((n+1:ℕ):ℝ)*countP (n+1))) +
       cumP (n+1) / (((n+1:ℕ):ℝ)*countP (n+1))) := by
    unfold topP
    rw [← first_add n]
    field_simp
    ring
  have v : baseP (n+1) - baseP n =
      ((n+1:ℕ):ℝ) * countP (n+1)*cumP (n+1) *
      (2-countP (n+1)/cumP (n+1) + cumP (n+1)/(((n+1:ℕ):ℝ)*countP (n+1)) *
        (1-countP (n+1)/cumP (n+1))^2) := by
    unfold baseP
    rw [show cumP n = cumP (n+1) - countP (n+1) by rw [cum_add]; ring]
    field_simp
    push_cast
    ring
  rw [u,v,mul_div_mul_left _ _ (by positivity : ((n+1:ℕ):ℝ)*countP (n+1)*cumP (n+1) ≠ 0)]
  rfl

#print axioms slope_ratio
#print axioms rate_eq
end OPAC038.Limit
