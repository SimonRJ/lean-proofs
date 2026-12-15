import TailClosure

/-!
# Radial estimates for centred top nodes

Subtracting the mean logarithmic radius makes the linear terms in the
total weight cancel. The difference is quadratic in the small shift and
proportional to the number of changed labels. The unchanged labels also
have a small change in their pair weights because of the two means.
-/

noncomputable section
open Real Finset
namespace OPAC038.Shift

def avg {N : ℕ} (s : Fin N → ℝ) := (∑ i, s i)/(N:ℝ)

def wt {N : ℕ} (s : Fin N → ℝ) (i : Fin N) := exp (s i - avg s)

variable {N : ℕ} {y : ℝ} {s t : Fin N → ℝ} {I : Finset (Fin N)}

theorem wt_pos (s : Fin N → ℝ) (i : Fin N) : 0 < wt s i := exp_pos _

/-- A supporting line at each endpoint bounds the secant after any
    chosen linear part has been subtracted. -/
theorem exp_secant {a b c L : ℝ} (ha : |exp a - c| ≤ L) (hb : |exp b - c| ≤ L) :
    |exp a - exp b - c*(a-b)| ≤ L*|a-b| := by
  have step {x z : ℝ} (hx : |exp x - c| ≤ L) :
      exp x - exp z - c*(x-z) ≤ L*|x-z| := by
    have w := mul_le_mul_of_nonneg_left (add_one_le_exp (z-x)) (exp_pos x).le
    rw [← exp_add,add_sub_cancel] at w
    have r := (le_abs_self ((exp x-c)*(x-z))).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hx (abs_nonneg _)))
    linarith only [w,r]
  have z := step (z:=a) hb
  rw [abs_sub_comm b a] at z
  exact abs_le.mpr ⟨by linarith only [z], step ha⟩

theorem exp_two {a : ℝ} (ha : |a| ≤ 1/2) : |exp a - 0| ≤ 2 := by
  rw [sub_zero,abs_of_pos (exp_pos a)]
  apply (exp_le_exp.mpr (abs_le.mp ha).2).trans
  exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem exp_lip {a b : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) :
    |exp a - exp b| ≤ 2*|a-b| := by
  simpa only [zero_mul,sub_zero] using exp_secant (exp_two ha) (exp_two hb)

theorem exp_near {a : ℝ} (ha : |a| ≤ 1/2) : |exp a - 1| ≤ 2*|a| := by
  simpa only [exp_zero,sub_zero] using exp_lip ha (by norm_num : |(0:ℝ)| ≤ 1/2)

theorem avg_mul (pn : 0 < N) (s : Fin N → ℝ) : (N:ℝ)*avg s = ∑ i, s i := by
  have p : (0:ℝ) < N := by exact_mod_cast pn
  exact mul_div_cancel₀ _ p.ne'

theorem avg_bound (pn : 0 < N) (hs : ∀ i, |s i| ≤ y/1000000) :
    |avg s| ≤ y/1000000 := by
  have p : (0:ℝ) < N := by exact_mod_cast pn
  apply le_of_mul_le_mul_left _ p
  rw [← abs_of_pos p,← abs_mul,abs_of_pos p,avg_mul pn]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul univ _ _ (fun i _ => hs i)

theorem center_bound (pn : 0 < N) (hs : ∀ i, |s i| ≤ y/1000000) (i : Fin N) :
    |s i - avg s| ≤ 2*y/1000000 := by
  have h := abs_sub_le (s i) 0 (avg s)
  rw [zero_sub,abs_neg,sub_zero] at h
  linarith only [h,hs i,avg_bound pn hs]

theorem pair_bound (pn : 0 < N) (hs : ∀ i, |s i| ≤ y/1000000) (i j : Fin N) :
    |(s i - avg s)+(s j - avg s)| ≤ 4*y/1000000 := by
  apply (abs_add_le _ _).trans
  linarith only [center_bound pn hs i,center_bound pn hs j]

theorem wt_near (pn : 0 < N) (p : 0 ≤ y) (q : y ≤ 1/100)
    (hs : ∀ i, |s i| ≤ y/1000000) (i : Fin N) :
    |wt s i - 1| ≤ y/100000 := by
  have h := center_bound pn hs i
  apply (exp_near (h.trans (by linarith only [q]))).trans
  linarith only [h,p]

theorem weight_near (pn : 0 < N) (p : 0 ≤ y) (q : y ≤ 1/100)
    (hs : ∀ i, |s i| ≤ y/1000000) (i j : Fin N) :
    |wt s i * wt s j - 1| ≤ y/100000 := by
  rw [wt,wt,← exp_add]
  have h := pair_bound pn hs i j
  apply (exp_near (h.trans (by linarith only [q]))).trans
  linarith only [h,p]

theorem changed (hs : ∀ i, |s i| ≤ y/1000000) (ht : ∀ i, |t i| ≤ y/1000000)
    (same : ∀ i ∈ I, s i = t i) :
    ∑ i, |s i - t i| ≤ (Iᶜ.card:ℝ)*(2*y/1000000) := by
  rw [← sum_add_sum_compl I, sum_eq_zero (fun i hi => by rw [same i hi,sub_self,abs_zero]),
    zero_add]
  have b (i : Fin N) (_ : i ∈ Iᶜ) : |s i - t i| ≤ 2*y/1000000 := by
    have h := abs_sub_le (s i) 0 (t i)
    rw [zero_sub,abs_neg,sub_zero] at h
    linarith only [h,hs i,ht i]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ b

theorem avg_change (pn : 0 < N) (hs : ∀ i, |s i| ≤ y/1000000)
    (ht : ∀ i, |t i| ≤ y/1000000) (same : ∀ i ∈ I, s i = t i) :
    (N:ℝ)*|avg s - avg t| ≤ (Iᶜ.card:ℝ)*(2*y/1000000) := by
  have p : (0:ℝ) < N := by exact_mod_cast pn
  rw [← abs_of_pos p,← abs_mul,mul_sub,avg_mul pn,avg_mul pn,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (changed hs ht same)

theorem stability (pn : 0 < N) (p : 0 ≤ y) (q : y ≤ 1/100)
    (hs : ∀ i, |s i| ≤ y/1000000) (ht : ∀ i, |t i| ≤ y/1000000)
    (same : ∀ i ∈ I, s i = t i) {i j : Fin N} (hi : i ∈ I) (hj : j ∈ I) :
    (N:ℝ)*|wt s i * wt s j - wt t i * wt t j| ≤ Iᶜ.card*y/100000 := by
  simp only [wt,← exp_add]
  have e := exp_lip ((pair_bound pn hs i j).trans (by linarith only [q]))
    ((pair_bound pn ht i j).trans (by linarith only [q]))
  rw [show (s i - avg s + (s j - avg s)) - (t i - avg t + (t j - avg t)) =
      -(2*(avg s - avg t)) by rw [same i hi,same j hj];ring,
      abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at e
  apply (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg N)).trans
  linarith only [avg_change pn hs ht same,mul_nonneg (Nat.cast_nonneg (α:=ℝ) Iᶜ.card) p]

theorem center_sum (pn : 0 < N) (s : Fin N → ℝ) :
    ∑ i, (s i - avg s) = 0 := by
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,avg_mul pn,sub_self]

theorem center_change (pn : 0 < N) (hs : ∀ i, |s i| ≤ y/1000000)
    (ht : ∀ i, |t i| ≤ y/1000000) (same : ∀ i ∈ I, s i = t i) :
    ∑ i, |(s i - avg s) - (t i - avg t)| ≤ (Iᶜ.card:ℝ)*(4*y/1000000) := by
  apply le_trans (b:=∑ i, (|s i - t i| + |avg s - avg t|))
  · apply sum_le_sum
    intro i _
    rw [show s i - avg s - (t i - avg t) = s i - t i + -(avg s - avg t) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [changed hs ht same,avg_change pn hs ht same]

/-- Removing the linear part before summing avoids a cost proportional
    to N in the sum of the centred radial weights. -/
theorem weight_change (pn : 0 < N) (p : 0 ≤ y) (q : y ≤ 1/100)
    (hs : ∀ i, |s i| ≤ y/1000000) (ht : ∀ i, |t i| ≤ y/1000000)
    (same : ∀ i ∈ I, s i = t i) :
    |(∑ i, wt s i) - (∑ i, wt t i)| ≤ (Iᶜ.card:ℝ)*y^2/10000000000 := by
  have e (i : Fin N) : |wt s i - wt t i - ((s i - avg s) - (t i - avg t))| ≤
      y/100000 * |(s i - avg s) - (t i - avg t)| := by
    simpa only [one_mul,wt] using exp_secant (wt_near pn p q hs i) (wt_near pn p q ht i)
  have r := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) (fun i _ => e i))
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,center_sum pn,center_sum pn,
    sub_zero,sub_zero,← Finset.mul_sum] at r
  apply r.trans
  apply (mul_le_mul_of_nonneg_left (center_change pn hs ht same) (by positivity : 0 ≤ y/100000)).trans
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) Iᶜ.card) (sq_nonneg y)]

theorem mass_bound (pn : 0 < N) (p : 0 ≤ y) (q : y ≤ 1/100)
    (hs : ∀ i, |s i| ≤ y/1000000) :
    |∑ i, wt s i| ≤ 2*(N:ℝ) := by
  have a (i : Fin N) : |wt s i| ≤ 2 := by
    rw [abs_of_pos (wt_pos s i)]
    linarith only [(abs_le.mp (wt_near pn p q hs i)).2,q]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using
    sum_le_card_nsmul univ _ _ (fun i _ => a i)

/-- The square of the sum of radial weights changes by O(N m y²),
    with m the number of changed labels. No non-vanishing is used. -/
theorem radial (pn : 0 < N) (p : 0 ≤ y) (q : y ≤ 1/100)
    (hs : ∀ i, |s i| ≤ y/1000000) (ht : ∀ i, |t i| ≤ y/1000000)
    (same : ∀ i ∈ I, s i = t i) :
    |(∑ i, wt s i)^2 - (∑ i, wt t i)^2| ≤ (N:ℝ)*Iᶜ.card*y^2/1000000 := by
  rw [sq_sub_sq,abs_mul]
  have w := (abs_add_le _ _).trans (add_le_add (mass_bound pn p q hs) (mass_bound pn p q ht))
  apply (mul_le_mul w (weight_change pn p q hs ht same) (abs_nonneg _) (by positivity)).trans
  linarith only [show 0 ≤ (N:ℝ)*Iᶜ.card*y^2 by positivity]

end OPAC038.Shift
