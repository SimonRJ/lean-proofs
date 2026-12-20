import AllTested
import AllExactScaleSlack

/-! The conditioning factor affects the constant in an Abel estimate.
Enlarge the coefficient of a long prefix to recover the smaller
logarithmic constant used in the fitted contour calculus. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree
open Singletons
variable {N L n : ℕ}

def amplified (n : ℕ) (j : Fin n) (i : Fin n) :=
  if 4*10^10 ≤ part j then 200000 * initial (part j) i else 0

theorem amplified_legal (n : ℕ) (j i : Fin n) : |amplified n j i| ≤ 1/2 := by
  unfold amplified initial
  split
  · rename_i hj
    have h : (200000:ℝ) ≤ √(part j:ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast (show 200000^2 ≤ part j by norm_num at hj ⊢; exact hj)
    split
    · rw [abs_of_nonneg (by positivity)]
      have p : 0 < √(part j:ℝ) := by linarith
      rw [← mul_div_assoc,mul_one, div_le_iff₀ (by positivity)]
      linarith
    · norm_num
  · norm_num

set_option exponentiation.threshold 5000 in
theorem amplified_budget :
    ∀ᶠ n : ℕ in atTop, budget (Index (More (Fin n) n) n) ≤ 100000 * log (n:ℝ) := by
  have sz : ∀ᶠ n : ℕ in atTop, Fintype.card (More (Fin n) n) ≤ (n+1)^4101 := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have b (d : ℕ) : Fintype.card (MoreAt (Fin n) n d) ≤ (n+1)^(d+4) := by
      simp only [MoreAt,Index,Fintype.card_sum,Fintype.card_fin]
      rw [pow_add,mul_comm ((n+1)^d)]
      have u : 1 ≤ (n+1)^d := Nat.one_le_pow _ _ (by omega)
      have l : n+(n+n+n+1) ≤ (n+1)^4 := by nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4)]
      exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right n u) _).trans
        (by rw [←add_mul];exact Nat.mul_le_mul_right _ l)
    exact b 4097
  filter_upwards [slack_log (ι:=fun n => More (Fin n) n) 4101 sz,
    eventually_ge_atTop (1:ℕ)] with n h hn
  have v := slack_nonnegative (More (Fin n) n) n
  unfold slack at v h
  have a := log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ))
  norm_num at h
  linarith

theorem long_prefix :
    ∀ᶠ n : ℕ in atTop, ∀ f, exceptions amplified n f = false → ∀ j : ℕ,
      4*10^10 ≤ j → j ≤ n →
      |(weight j f:ℝ) - lengthScale n * partialMean (lengthScale n) j| ≤
        (lengthScale n:ℝ) * √(j:ℝ) * (3*log (n:ℝ)) := by
  have g : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [amplified_budget,g.eventually (eventually_ge_atTop 1000000),
    eventually_gt_atTop (0:ℕ)] with n room huge hn
  intro f ok j hj le
  let a := initial (N:=n) j
  let L := lengthScale n
  have pos := length_positive hn
  have pl : 0 < (L:ℝ) := by exact_mod_cast pos
  have jp : 0 < j := by omega
  let v : Fin n := ⟨j-1,by omega⟩
  have eq : part v = j := by simp [part,v];omega
  have h := ((good_iff amplified n f).mp ok).2 (.inr (.inl v))
  have b : padded (amplified n) (.inl v) = fun i => 200000 * a i := by
    funext i
    change amplified n v i = _
    rw [amplified,eq,if_pos hj]
  have vx : variance (fun i => 200000*a i) = 200000^2*(1/2:ℝ) := by
    rw [← prefix_variance jp le]
    unfold a variance
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  have tx : test L (fun i => 200000*a i) f = 200000 * test L a f := by
    simp only [test,mul_sum,mul_assoc]
  rw [family,b,vx,tx,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<200000)] at h
  have u : |test L a f| ≤ 3*log (n:ℝ)/2 := by linarith only [h,room,huge]
  unfold a at u
  rw [prefix_test L f le,abs_mul,abs_of_pos (by positivity : 0 < 1/(2*√(j:ℝ))),
    one_div,inv_mul_le_iff₀ (by positivity)] at u
  have w := mul_le_mul_of_nonneg_left u pl.le
  rw [← abs_of_pos pl,← abs_mul, abs_of_pos pl,mul_sub,mul_div_cancel₀ _ pl.ne'] at w
  exact w.trans_eq (by ring)

#print axioms amplified_budget
#print axioms long_prefix
end OPAC038.Tilt.ExactDegree
