import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Elementary polynomial facts used in the degree-eight certificate

* `coeffs_zero`: a polynomial of degree `< k` vanishing at `k` distinct points is zero
  (used for Lemma 5.1, six-row uniqueness).
* `top_coeff_zero`, `high_coeffs_zero`: a polynomial bounded by `C tᴰ` along the natural numbers
  has no terms of degree `> D` (Lemmas 4.1 and 7.2).
* `delta6`: the sixth forward difference of a polynomial of degree `≤ 6` is `720` times its
  leading coefficient.
-/

open Finset Polynomial

namespace Miura8

/-- `∑_{i,j ≤ 6} c i j xⁱ yʲ`: a polynomial of degree at most `6` in each variable. -/
def ev6 (c : ℕ → ℕ → ℚ) (x y : ℚ) : ℚ := ∑ i ∈ range 7, ∑ j ∈ range 7, c i j * x ^ i * y ^ j

/-- `∑_{k ≤ 6} e k xᵏ`: a polynomial of degree at most `6`. -/
def ev6u (e : ℕ → ℚ) (x : ℚ) : ℚ := ∑ k ∈ range 7, e k * x ^ k

/-- A polynomial with `k` coefficients that vanishes on a set of at least `k` points is zero. -/
lemma coeffs_zero (k : ℕ) (a : ℕ → ℚ) (s : Finset ℚ) (hs : k ≤ s.card)
    (h : ∀ x ∈ s, ∑ i ∈ range k, a i * x ^ i = 0) : ∀ i < k, a i = 0 := by
  intro i hi
  set p : ℚ[X] := ∑ j ∈ range k, C (a j) * X ^ j with hp
  have hev : ∀ x, p.eval x = ∑ j ∈ range k, a j * x ^ j := by
    intro x; simp [hp, eval_finset_sum]
  have hdeg : p.natDegree < s.card := by
    have : p.natDegree ≤ k - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro j hj; rw [mem_range] at hj
      exact (natDegree_C_mul_X_pow_le (a j) j).trans (by omega)
    omega
  have hp0 : p = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s (fun x hx => by rw [hev]; exact h x hx) hdeg
  have := congrArg (fun q : ℚ[X] => q.coeff i) hp0
  simp only [hp, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [sum_eq_single i (fun j _ hji => by rw [if_neg (Ne.symm hji)]) (fun h' => absurd (mem_range.2 hi) h'),
    if_pos rfl] at this
  exact this

/-- The top coefficient of a polynomial bounded by `C tᴰ` (`D` below the top degree) vanishes. -/
lemma top_coeff_zero (K D : ℕ) (hDK : D < K) (E : ℕ → ℚ) (C : ℚ) (T : ℕ)
    (hb : ∀ t : ℕ, T ≤ t → |∑ r ∈ range (K + 1), E r * (t : ℚ) ^ r| ≤ C * (t : ℚ) ^ D) :
    E K = 0 := by
  by_contra ha
  set S := ∑ r ∈ range K, |E r|
  have hapos : 0 < |E K| := abs_pos.2 ha
  obtain ⟨t0, ht0⟩ := exists_nat_gt ((|C| + S) / |E K|)
  set t := max (max t0 T) 1
  have ht1 : (1 : ℚ) ≤ t := by exact_mod_cast le_max_right _ _
  have htT : T ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have htt0 : (t0 : ℚ) ≤ t := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
  have hb' := hb t htT
  rw [sum_range_succ] at hb'
  have htpos : (0 : ℚ) < t := by linarith
  -- bound on the lower terms
  have hlow : |∑ r ∈ range K, E r * (t : ℚ) ^ r| ≤ S * (t : ℚ) ^ (K - 1) := by
    calc |∑ r ∈ range K, E r * (t : ℚ) ^ r| ≤ ∑ r ∈ range K, |E r * (t : ℚ) ^ r| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ range K, |E r| * (t : ℚ) ^ (K - 1) := by
          apply sum_le_sum; intro r hr; rw [mem_range] at hr
          rw [abs_mul, abs_of_pos (pow_pos htpos r)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by omega)) (abs_nonneg _)
      _ = S * (t : ℚ) ^ (K - 1) := by rw [← sum_mul]
  have hD : (t : ℚ) ^ D ≤ (t : ℚ) ^ (K - 1) := pow_le_pow_right₀ ht1 (by omega)
  have hS : 0 ≤ S := sum_nonneg (fun r _ => abs_nonneg _)
  have htop : |E K| * (t : ℚ) ^ K ≤ (|C| + S) * (t : ℚ) ^ (K - 1) := by
    have e1 : |E K * (t : ℚ) ^ K| = |E K| * (t : ℚ) ^ K := by
      rw [abs_mul, abs_of_pos (pow_pos htpos K)]
    have e2 : |E K * (t : ℚ) ^ K| ≤ |∑ r ∈ range K, E r * (t : ℚ) ^ r +
        E K * (t : ℚ) ^ K| + |∑ r ∈ range K, E r * (t : ℚ) ^ r| := by
      have := abs_sub_abs_le_abs_sub (∑ r ∈ range K, E r * (t : ℚ) ^ r + E K * (t : ℚ) ^ K)
        (∑ r ∈ range K, E r * (t : ℚ) ^ r)
      rw [add_sub_cancel_left] at this
      have h2 := abs_add (∑ r ∈ range K, E r * (t : ℚ) ^ r + E K * (t : ℚ) ^ K)
        (-(∑ r ∈ range K, E r * (t : ℚ) ^ r))
      rw [abs_neg, show ∑ r ∈ range K, E r * (t : ℚ) ^ r + E K * (t : ℚ) ^ K +
        -∑ r ∈ range K, E r * (t : ℚ) ^ r = E K * (t : ℚ) ^ K by ring] at h2
      exact h2
    have hC : C * (t : ℚ) ^ D ≤ |C| * (t : ℚ) ^ (K - 1) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hD (abs_nonneg C))
    nlinarith [e1, e2, hb', hlow, hC]
  have hK : (t : ℚ) ^ K = t * (t : ℚ) ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hK] at htop
  have hpow : 0 < (t : ℚ) ^ (K - 1) := pow_pos htpos _
  have h3 : |E K| * t ≤ |C| + S := by
    have : (|E K| * t) * (t : ℚ) ^ (K - 1) ≤ (|C| + S) * (t : ℚ) ^ (K - 1) := by
      calc (|E K| * t) * (t : ℚ) ^ (K - 1) = |E K| * (t * (t : ℚ) ^ (K - 1)) := by ring
        _ ≤ _ := htop
    exact le_of_mul_le_mul_right this hpow
  have h4 : (|C| + S) / |E K| < t := lt_of_lt_of_le ht0 htt0
  rw [div_lt_iff₀ hapos] at h4
  linarith

/-- All coefficients above degree `D` of a polynomial bounded by `C tᴰ` vanish. -/
lemma high_coeffs_zero (D : ℕ) (E : ℕ → ℚ) (C : ℚ) (T : ℕ) : ∀ K,
    (∀ t : ℕ, T ≤ t → |∑ r ∈ range (K + 1), E r * (t : ℚ) ^ r| ≤ C * (t : ℚ) ^ D) →
    ∀ r, D < r → r ≤ K → E r = 0 := by
  intro K
  induction K with
  | zero => intro _ r h1 h2; omega
  | succ K ih =>
    intro hb r h1 h2
    by_cases hK : D < K + 1
    · have hE := top_coeff_zero (K + 1) D hK E C T hb
      rcases Nat.lt_or_ge r (K + 1) with hr | hr
      · apply ih _ r h1 (by omega)
        intro t ht
        have := hb t ht
        rwa [sum_range_succ _ (K + 1), hE, zero_mul, add_zero] at this
      · rw [show r = K + 1 by omega]; exact hE
    · omega

/-- Regrouping a bivariate polynomial along the ray `(α t, t)` by total degree. -/
lemma ev6_ray (c : ℕ → ℕ → ℚ) (α t : ℚ) :
    ev6 c (α * t) t = ∑ r ∈ range 13,
      (∑ i ∈ range 7, ∑ j ∈ range 7, if i + j = r then c i j * α ^ i else 0) * t ^ r := by
  have key : ∀ i ∈ range 7, ∀ j ∈ range 7, ∑ r ∈ range 13,
      (if i + j = r then c i j * α ^ i else 0) * t ^ r = c i j * (α * t) ^ i * t ^ j := by
    intro i hi j hj; rw [mem_range] at hi hj
    simp_rw [ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_range.2 (by omega)), mul_pow, pow_add]; ring
  rw [show (∑ r ∈ range 13, (∑ i ∈ range 7, ∑ j ∈ range 7,
      if i + j = r then c i j * α ^ i else 0) * t ^ r) = ∑ i ∈ range 7, ∑ j ∈ range 7,
      ∑ r ∈ range 13, (if i + j = r then c i j * α ^ i else 0) * t ^ r by
    simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]]
  unfold ev6
  apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj; exact (key i hi j hj).symm

/-- If a bivariate polynomial of degree `≤ 6` in each variable is bounded by `B (m+n)⁵` on a
quadrant, then all its coefficients of total degree `≥ 6` vanish (Lemma 7.2). -/
lemma bivariate_low_degree (c : ℕ → ℕ → ℚ) (B : ℚ) (T : ℕ)
    (hb : ∀ m n : ℕ, T ≤ m → T ≤ n → |ev6 c m n| ≤ B * ((m : ℚ) + n) ^ 5) :
    ∀ i j, i < 7 → j < 7 → 5 < i + j → c i j = 0 := by
  -- along each ray `(α t, t)`, the coefficients of degree `≥ 6` vanish
  have hray : ∀ α : ℕ, 1 ≤ α → ∀ r, 5 < r → r ≤ 12 →
      ∑ i ∈ range 7, ∑ j ∈ range 7, (if i + j = r then c i j * (α : ℚ) ^ i else 0) = 0 := by
    intro α hα
    apply high_coeffs_zero 5 _ (B * ((α : ℚ) + 1) ^ 5) T 12
    intro t ht
    have h := hb (α * t) t (le_trans ht (Nat.le_mul_of_pos_left t hα)) ht
    push_cast at h
    rw [← ev6_ray]
    calc |ev6 c (α * t) t| ≤ B * ((α : ℚ) * t + t) ^ 5 := h
      _ = B * ((α : ℚ) + 1) ^ 5 * (t : ℚ) ^ 5 := by ring
  intro i j hi hj hij
  have hr := fun α hα => hray α hα (i + j) hij (by omega)
  -- as a polynomial in `α` of degree `≤ 6`, vanishing at `α = 1, …, 7`
  have hpoly : ∀ x ∈ (range 7).image (fun k : ℕ => ((k + 1 : ℕ) : ℚ)),
      ∑ i' ∈ range 7, (∑ j' ∈ range 7, if i' + j' = i + j then c i' j' else 0) * x ^ i' = 0 := by
    intro x hx
    simp only [mem_image, mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    refine Eq.trans ?_ (hr (k + 1) (by omega))
    apply sum_congr rfl; intro i' _
    rw [sum_mul]; apply sum_congr rfl; intro j' _
    split_ifs <;> simp
  have hcard : 7 ≤ ((range 7).image (fun k : ℕ => ((k + 1 : ℕ) : ℚ))).card := by
    rw [card_image_of_injective _ (fun a b h => by simpa using h)]; simp
  have := coeffs_zero 7 _ _ hcard hpoly i hi
  rw [sum_eq_single j (fun j' _ hj' => by rw [if_neg (by omega)])
    (fun h' => absurd (mem_range.2 hj) h'), if_pos rfl] at this
  exact this

/-- A univariate polynomial of degree `≤ 6` bounded by `B t⁵` has vanishing `t⁶` coefficient. -/
lemma univariate_low_degree (e : ℕ → ℚ) (B : ℚ) (T : ℕ)
    (hb : ∀ t : ℕ, T ≤ t → |ev6u e t| ≤ B * (t : ℚ) ^ 5) : e 6 = 0 :=
  top_coeff_zero 6 5 (by norm_num) e B T (fun t ht => hb t ht)

/-- The sixth forward difference. -/
def delta6 (f : ℕ → ℚ) (t : ℕ) : ℚ :=
  f t - 6 * f (t + 1) + 15 * f (t + 2) - 20 * f (t + 3) + 15 * f (t + 4) - 6 * f (t + 5) +
    f (t + 6)

lemma delta6_ev6u (e : ℕ → ℚ) (t : ℕ) : delta6 (fun n => ev6u e n) t = 720 * e 6 := by
  simp only [delta6, ev6u, sum_range_succ, sum_range_zero]; push_cast; ring

/-- Coefficient bound for a polynomial of total degree `≤ 5`. -/
lemma abs_ev6_le (c : ℕ → ℕ → ℚ) (hc : ∀ i j, 5 < i + j → c i j = 0) (x y : ℚ) (hx : 1 ≤ x)
    (hy : 1 ≤ y) :
    |ev6 c x y| ≤ (∑ i ∈ range 7, ∑ j ∈ range 7, |c i j|) * (x + y) ^ 5 := by
  unfold ev6
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  by_cases h : 5 < i + j
  · rw [hc i j h]; simp
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ x ^ i),
      abs_of_nonneg (by positivity : (0 : ℚ) ≤ y ^ j), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc x ^ i * y ^ j ≤ (x + y) ^ i * (x + y) ^ j := by
          apply mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) i)
            (pow_le_pow_left₀ (by linarith) (by linarith) j) (by positivity) (by positivity)
      _ = (x + y) ^ (i + j) := by rw [pow_add]
      _ ≤ (x + y) ^ 5 := pow_le_pow_right₀ (by linarith) (by omega)

lemma abs_ev6u_le (e : ℕ → ℚ) (he : e 6 = 0) (x : ℚ) (hx : 1 ≤ x) :
    |ev6u e x| ≤ (∑ k ∈ range 7, |e k|) * x ^ 5 := by
  unfold ev6u
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [mem_range] at hk
  by_cases h : k = 6
  · rw [h, he]; simp
  · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ x ^ k)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) (abs_nonneg _)

end Miura8
