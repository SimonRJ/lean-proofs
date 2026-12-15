import SliceScale
/-! A discrete variation estimate for the two ideal scalar moments.
Comparison uses the whole prefix discrepancy at the scale of its
right endpoint. -/
noncomputable section
open Finset Real
namespace OPAC038.Torus.Iterated.Fitted.Outside.IdealAbel

def q (p x : ℝ) := p * exp (-x) / (1 + p * exp (-x))
def w (p : ℝ) (r : ℕ) (x : ℝ) := x^(r-1) * q p x
variable {x d p : ℝ} {r : ℕ}

theorem q_le (hp : 0 < p) (h1 : p ≤ 1) (x : ℝ) :
    0 ≤ q p x ∧ q p x ≤ exp (-x) := by
  unfold q
  exact ⟨by positivity, (div_le_self (by positivity) (le_add_of_nonneg_right
    (by positivity))).trans (mul_le_of_le_one_left (exp_pos _).le h1)⟩

theorem q_change (hp : 0 < p) (h1 : p ≤ 1) (hd : 0 < d) (x : ℝ) :
    |q p (x+d)-q p x| ≤ d * exp (-x) := by
  let a := p * exp (-x)
  let b := p * exp (-(x+d))
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 < a := by unfold a; positivity
  have e : b ≤ a := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hp.le
  have t : a-b ≤ d * exp (-x) := by
    unfold a b
    rw [neg_add,Real.exp_add,← mul_assoc,← mul_one_sub]
    exact (mul_le_mul (mul_le_of_le_one_left (exp_pos _).le h1)
      (show 1 - exp (-d) ≤ d by linarith only [Real.add_one_le_exp (-d)])
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd.le))) (exp_pos _).le).trans_eq
        (mul_comm _ _)
  rw [abs_sub_comm]
  change |a/(1+a) - b/(1+b)| ≤ _
  rw [show a/(1+a)-b/(1+b) = (a-b)/((1+a)*(1+b)) by field_simp; ring,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr e) (by positivity))]
  refine (div_le_self (sub_nonneg.mpr e) ?_).trans t
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right ha.le) (le_add_of_nonneg_right hb.le)

theorem w_bounds (hp : 0 < p) (h1 : p ≤ 1) (hr : r=1 ∨ r=2)
    (hd : 0 < d) (hx : 0 ≤ x) :
    |w p r x| ≤ (1+x) * exp (-x) ∧
    |w p r (x+d) - w p r x| ≤ d * ((1+x) * exp (-x)) := by
  have ⟨a,b⟩ := q_le hp h1 x
  have ⟨c,e⟩ := q_le hp h1 (x+d)
  have l := q_change hp h1 hd x
  have f := exp_pos (-x)
  rcases hr with rfl|rfl
  · simp only [w, Nat.sub_self, pow_zero, one_mul]
    rw [abs_of_nonneg a]
    exact ⟨b.trans (le_mul_of_one_le_left f.le (le_add_of_nonneg_right hx)),
      l.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left f.le (le_add_of_nonneg_right hx)) hd.le)⟩
  · norm_num only [w,Nat.reduceSub,pow_one]
    rw [abs_of_nonneg (mul_nonneg hx a)]
    refine ⟨(mul_le_mul_of_nonneg_left b hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) f.le),?_⟩
    rw [show (x+d)*q p (x+d)-x*q p x = x*(q p (x+d)-q p x)+d*q p (x+d) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_pos hd,abs_of_nonneg c]
    have t := e.trans (Real.exp_le_exp.mpr (show -(x+d) ≤ -x by linarith))
    linarith only [mul_le_mul_of_nonneg_left l hx,mul_le_mul_of_nonneg_left t hd.le]

theorem polynomial (hx : 0 ≤ x) :
    (1+x)^3 * exp (-x) ≤ 64 * exp (-(x/4)) := by
  have b : 1+x ≤ 4 * exp (x/4) := by linarith only [Real.add_one_le_exp (x/4)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 3)
    (exp_pos _).le).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  norm_num
  ring

theorem finite {A Y : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (hr : r=1 ∨ r=2)
    (hd : 0 < d) (hY : 0 < Y) (ha : 0 < A) (t : ℕ → ℝ)
    (h : ∀ j : ℕ, Y * |∑ i ∈ range j, t i| ≤ A * (1+d*j)^2) (N : ℕ) :
    Y * |∑ i ∈ range N, w p r (d*((i:ℝ)+1)) * t i| ≤ 320*A := by
  let W := fun i : ℕ => w p r (d*((i:ℝ)+1))
  have endcap (j : ℕ) :
      Y * |W (j-1) * (∑ i ∈ range j, t i)| ≤ 64*A := by
    by_cases e : j=0
    · simp [e]; positivity
    have hj : ((j-1:ℕ):ℝ)+1 = j := by exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ j))
    have hj' : 0 ≤ d*j := by positivity
    have v := (w_bounds hp h1 hr hd hj').1
    rw [abs_mul, mul_left_comm, show W (j-1) = w p r (d*j) by unfold W; rw [hj]]
    refine (mul_le_mul v (h j) (by positivity) (by positivity)).trans ?_
    have b := (polynomial hj').trans (mul_le_of_le_one_right (by norm_num)
      (Real.exp_le_one_iff.mpr (by linarith only [hj'])))
    linarith only [mul_le_mul_of_nonneg_right b ha.le]
  have term (i : ℕ) :
      Y * |(W (i+1)-W i) * ∑ j ∈ range (i+1), t j| ≤
      (64*A*d) * exp (-(d/4*((i:ℝ)+1))) := by
    have ih : 0 ≤ d*((i:ℝ)+1) := by positivity
    have b := h (i+1)
    rw [Nat.cast_succ] at b
    rw [abs_mul,mul_left_comm,show W (i+1) = w p r (d*((i:ℝ)+1)+d) by
      unfold W; rw [Nat.cast_succ]; congr 1; ring]
    refine (mul_le_mul (w_bounds hp h1 hr hd ih).2 b (by positivity) (by positivity)).trans ?_
    rw [show d/4*((i:ℝ)+1) = (d*((i:ℝ)+1))/4 by ring]
    linarith only [mul_le_mul_of_nonneg_left (polynomial ih) (show 0 ≤ A*d by positivity)]
  have e := Finset.sum_range_by_parts W t N
  simp only [smul_eq_mul] at e
  change Y * |∑ i ∈ range N, W i * t i| ≤ _
  rw [e]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hY.le).trans ?_
  rw [mul_add]
  refine (add_le_add (endcap N) (mul_le_mul_of_nonneg_left
    (Finset.abs_sum_le_sum_abs _ _) hY.le)).trans ?_
  rw [Finset.mul_sum]
  refine (add_le_add le_rfl (sum_le_sum (fun i _ => term i))).trans ?_
  rw [← Finset.mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (OPAC038.Tilt.Sweep.scaled_geometric (show 0 < d/4 by positivity) (N-1)) (by positivity))).trans_eq ?_
  field_simp
  <;> ring

end OPAC038.Torus.Iterated.Fitted.Outside.IdealAbel

