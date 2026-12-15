import CompactDeletion

/-!
## The compact Gaussian density at a prescribed trace

The box restrictions belong to the domain of integration. All identities
below hold pointwise in ambient coordinates, including at collisions.
The number of retained coordinates p may be smaller than the original
Gaussian parameter N.
-/
noncomputable section
open Real Finset
namespace OPAC038.Compact.Slice
open Powers
variable {p N d : ℕ} {s g R : ℝ} {x : Fin p → ℝ}

def weight (N : ℕ) (x : Fin p → ℝ) :=
  exp (-(N:ℝ)*(∑ i, (x i)^2)/2) * delta x ^ 2

def shift (x : Fin p → ℝ) (δ : ℝ) := fun i => x i + δ

def center (x : Fin p → ℝ) := fun i => x i - (∑ j, x j)/(p:ℝ)

theorem weight_cont (N : ℕ) : Continuous (weight (p:=p) N) := by
  have q : Continuous (fun x : Fin p → ℝ => ∑ i, (x i)^2) :=
    continuous_finset_sum _ (fun i _ => (continuous_apply i).pow _)
  exact ((continuous_const.mul q).div_const _).rexp.mul (delta_cont.pow _)

theorem weight_nonneg (N : ℕ) (x : Fin p → ℝ) : 0 ≤ weight N x :=
  mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem center_cont (p : ℕ) : Continuous (center (p:=p)) := by
  have e : Continuous (fun x : Fin p → ℝ => ∑ i, x i) :=
    continuous_finset_sum _ (fun i _ => continuous_apply i)
  exact continuous_pi fun i => (continuous_apply i).sub (e.div_const _)

theorem delta_shift (x : Fin p → ℝ) (δ : ℝ) : delta (shift x δ) = delta x := by
  simp only [shift,delta,add_sub_add_right_eq_sub]

theorem trace_shift (x : Fin p → ℝ) (δ : ℝ) :
    ∑ i, shift x δ i = (∑ i, x i) + p*δ := by
  simp only [shift,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem square_shift (x : Fin p → ℝ) (δ : ℝ) :
    (∑ i, (shift x δ i)^2) = (∑ i, (x i)^2) + 2*δ*(∑ i, x i) + p*δ^2 := by
  simp only [shift,add_sq,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum]
  ring

theorem weight_shift (N : ℕ) (x : Fin p → ℝ) (δ : ℝ) :
    weight N (shift x δ) =
    weight N x * exp (-(N:ℝ) * (2*δ*(∑ i, x i) + p*δ^2)/2) := by
  rw [weight,delta_shift,square_shift,weight,mul_right_comm (exp _) (delta x ^ 2),← exp_add]
  congr 2
  ring

theorem trace_change (hp : 0 < p) (hs : ∑ i, x i = s) (g : ℝ) :
    ∑ i, shift x ((g-s)/(p:ℝ)) i = g := by
  rw [trace_shift,hs,mul_div_cancel₀ _ (by positivity : (p:ℝ) ≠ 0)]
  ring

theorem weight_change (N : ℕ) (hp : 0 < p) (hs : ∑ i, x i = s) (g : ℝ) :
    weight N (shift x ((g-s)/(p:ℝ))) =
    weight N x * exp ((N:ℝ)*(s^2-g^2)/(2*p)) := by
  rw [weight_shift,hs]
  congr 2
  field_simp
  ring

theorem center_eq (x : Fin p → ℝ) :
    center x = shift x ((0-(∑ i, x i))/(p:ℝ)) := by
  funext i
  simp [center,shift,sub_eq_add_neg,neg_div]

theorem center_trace (hp : 0 < p) (x : Fin p → ℝ) : ∑ i, center x i = 0 := by
  rw [center_eq]
  exact trace_change hp rfl 0

theorem weight_center (N : ℕ) (hp : 0 < p) (x : Fin p → ℝ) :
    weight N x = weight N (center x) * exp (-(N:ℝ)*(∑ i, x i)^2/(2*p)) := by
  rw [center_eq,weight_change N hp rfl 0,mul_assoc,← exp_add,
    show (N:ℝ)*((∑ i, x i)^2-0^2)/(2*p) + -(N:ℝ)*(∑ i, x i)^2/(2*p) = 0 by ring,
    exp_zero,mul_one]

theorem weight_full (hp : 0 < p) (x : Fin p → ℝ) :
    weight p x = weight p (center x) * exp (-((∑ i, x i)^2)/2) := by
  rw [weight_center p hp x]
  congr 2
  field_simp
  ring

theorem trace_bound (b : ∀ i, |x i| ≤ R) : |∑ i, x i| ≤ p*R := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul Finset.univ (fun i => |x i|) R (fun i _ => b i)

theorem center_box (hp : 0 < p) (b : ∀ i, |x i| ≤ R) (i : Fin p) :
    |center x i| ≤ 2*R := by
  have e : |(∑ j, x j)/(p:ℝ)| ≤ R := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (p:ℝ)),div_le_iff₀ (by positivity),mul_comm]
    exact trace_bound b
  exact (abs_sub _ _).trans (by linarith only [e,b i])

theorem shift_box (hp : 0 < p) (hs : ∑ i, x i = s) (b : ∀ i, |x i| ≤ R)
    (hr : 1 ≤ R) (hg : |g| ≤ 1) (i : Fin p) :
    |shift x ((g-s)/(p:ℝ)) i| ≤ 3*R := by
  have e : |g/(p:ℝ)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (p:ℝ)),div_le_iff₀ (by positivity),one_mul]
    exact hg.trans (by exact_mod_cast hp)
  rw [show shift x ((g-s)/(p:ℝ)) i = center x i + g/(p:ℝ) by
    rw [shift,center,hs,sub_div];ring]
  exact (abs_add_le _ _).trans (by linarith only [center_box hp b i,e,hr])

/-- Exact cancellation of the trace penalty with a constant loss when
    at least nine tenths of the original block are retained. -/
theorem trace_cost (hp : 0 < p) (le : p ≤ N) (near : 9*N ≤ 10*p)
    (hs : ∑ i, x i = s) (hg : |g| ≤ 1) :
    exp (s^2/2) * weight N x ≤
      exp (5/9) * weight N (shift x ((g-s)/(p:ℝ))) := by
  have a : (p:ℝ) ≤ N := by exact_mod_cast le
  have b : 9*(N:ℝ) ≤ 10*p := by exact_mod_cast near
  have v : g^2 ≤ 1 := by
    have t := pow_le_pow_left₀ (abs_nonneg _) hg 2
    rwa [sq_abs,one_pow] at t
  rw [weight_change N hp hs,mul_comm (weight N x),← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _)
  rw [exp_le_exp,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg s),
    mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) N),b]

end OPAC038.Compact.Slice
