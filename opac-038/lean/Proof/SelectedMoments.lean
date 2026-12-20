import CofinalProfiles

/-!
# Unconditional moment estimates for the retained profiles

m = 0, 1 and 3 correspond to powers 1, 2 and 4 of the cycle length.
Errors are measured against explicit finite geometric means.
-/
noncomputable section
open Finset Real
namespace OPAC038.Tilt
open Singletons
variable {d n M L : ℕ} {f : ℕ → ℕ}

namespace Moments

def cutoff (d : ℕ) := scale d * (82+48*d)
def error (d : ℕ) := (scale d:ℝ)*√(cutoff d:ℝ)*factor d

theorem range_cut (h : 64 ≤ d) :
    0 < cutoff d ∧ cutoff d ≤ width d := by
  have u := (scale_big h).2
  have t : 2^d ≤ scale d := Nat.pow_le_pow_right (by decide) (by omega : d ≤ 8*d)
  have v := adequate d h
  have c : 82+48*d ≤ 8*scale d := by omega
  have z := Nat.mul_le_mul_left (scale d) c
  unfold cutoff width
  exact ⟨by unfold scale; positivity,by rw [pow_two, mul_left_comm 8];exact z⟩

theorem outside (g : Estimates d f) (k : ℕ) (h : cutoff d < k) : f k = 0 := by
  apply g.absent
  have e : (cutoff d:ℝ) = scale d * (1+factor d) := by
    unfold cutoff factor
    push_cast
    ring
  rw [← e]
  exact_mod_cast h

theorem degree (S : Sampling d n M) (hf : Profile n f) (g : Estimates d f) :
    |(n:ℝ) - scale d * partialMean (scale d) (cutoff d)| ≤ error d := by
  obtain ⟨a,b⟩ := range_cut S.big
  have w : weight (cutoff d) f = n := by
    have eq := hf.2.2
    unfold weight at *
    rcases le_total n (cutoff d) with hn|hn
    · rw [Divisor.extend _ hn (by intro i hi;rw [hf.2.1 i hi,mul_zero])]
      exact eq
    · rw [Divisor.extend _ hn (by intro i hi;rw [outside g i hi,mul_zero])] at eq
      exact eq
  simpa only [w] using g.exactCenter (cutoff d) a b

def diff (L : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  ((i:ℝ)+1)*f (i+1) - L*center (((i:ℝ)+1)/L)

theorem envelope_prefix (hd : 64 ≤ d) (g : Estimates d f) {j : ℕ}
    (hj : j ≤ cutoff d) :
    |∑ i ∈ Finset.range j, diff (scale d) f i| ≤ error d := by
  have nn : 0 ≤ factor d := by unfold factor; positivity
  by_cases h : j = 0
  · simp [h];unfold error; positivity
  have a := g.exactCenter j (by omega) (hj.trans (range_cut hd).2)
  rw [weight_eq,partialMean,Finset.mul_sum,← Finset.sum_sub_distrib] at a
  exact a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast hj)) (by positivity)) nn)

theorem abel {E : ℝ} {q : ℕ} (a t : ℕ → ℝ) (mon : Monotone a)
    (nn : ∀ k, 0 ≤ a k) (he : 0 ≤ E)
    (h : ∀ j ≤ q, |∑ i ∈ Finset.range j, t i| ≤ E) :
    |∑ i ∈ Finset.range q, a i * t i| ≤ 2*a (q-1)*E := by
  have r := Finset.sum_range_by_parts a t q
  simp only [smul_eq_mul] at r
  rw [r]
  apply (abs_sub _ _).trans
  have c : |∑ i ∈ Finset.range (q-1), (a (i+1)-a i) *
        ∑ j ∈ Finset.range (i+1), t j| ≤ (a (q-1)-a 0)*E := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [← Finset.sum_range_sub a (q-1),Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have p : 0 ≤ a (i+1)-a i := sub_nonneg.mpr (mon (by omega))
    rw [abs_mul,abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_left (h _ (by have := mem_range.mp hi;omega)) p
  rw [abs_mul,abs_of_nonneg (nn _)]
  linarith only [c,mul_nonneg (nn 0) he,
    mul_le_mul_of_nonneg_left (h q le_rfl) (nn (q-1))]

def empirical (m T : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ Finset.range T, ((i:ℝ)+1)^(m+1)*f (i+1)

def expected (m T L : ℕ) :=
  ∑ i ∈ Finset.range T, ((i:ℝ)+1)^m * ((L:ℝ)*center (((i:ℝ)+1)/L))

theorem power (m : ℕ) (hd : 64 ≤ d) (g : Estimates d f) :
    |empirical m (cutoff d) f - expected m (cutoff d) (scale d)| ≤
      2*(cutoff d:ℝ)^m*error d := by
  let a := fun i : ℕ => ((i:ℝ)+1)^m
  have mon : Monotone a := by
    intro i j hij
    exact pow_le_pow_left₀ (by positivity : (0:ℝ)≤(i:ℝ)+1)
      (show (i:ℝ)+1 ≤ (j:ℝ)+1 by exact_mod_cast Nat.add_le_add_right hij 1) m
  have a₀ : ∀ i, 0 ≤ a i := fun i => by unfold a;positivity
  have e : 0 ≤ error d := by unfold error factor; positivity
  have b := abel (q:=cutoff d) a (diff (scale d) f) mon a₀ e
    (fun _ hj => envelope_prefix hd g hj)
  have z : a (cutoff d - 1) = (cutoff d:ℝ)^m := by
    unfold a
    rw [Nat.cast_sub (range_cut hd).1,Nat.cast_one, sub_add_cancel]
  rw [z] at b
  unfold empirical expected
  rw [← Finset.sum_sub_distrib]
  simp only [a,diff,mul_sub,← mul_assoc] at b
  simp only [pow_succ,← mul_assoc]
  exact b

theorem continuation (m : ℕ) (g : Estimates d f) {T : ℕ} (t : cutoff d ≤ T) :
    empirical m T f = empirical m (cutoff d) f := by
  unfold empirical
  symm
  apply Finset.sum_subset (Finset.range_mono t)
  intro i _ h
  rw [outside g _ (by have := mt Finset.mem_range.mpr h;omega)]
  simp

theorem second (hd : 64 ≤ d) (g : Estimates d f) :
    |empirical 1 (cutoff d) f - expected 1 (cutoff d) (scale d)| ≤
      2*(cutoff d:ℝ)*error d := by simpa only [pow_one] using power 1 hd g

theorem fourth (hd : 64 ≤ d) (g : Estimates d f) :
    |empirical 3 (cutoff d) f - expected 3 (cutoff d) (scale d)| ≤
      2*(cutoff d:ℝ)^3*error d := power 3 hd g

/-- The degree scale is governed by a deterministic finite sum. -/
theorem calibrated (S : Sampling d n M) (hf : Profile n f) (g : Estimates d f) :
    |(M:ℝ)^2 - scale d*partialMean (scale d) (cutoff d)| ≤ (M:ℝ)+error d := by
  have a : (M:ℝ)*M ≤ n+M := by exact_mod_cast S.lowerSquare
  have b : (n:ℝ) ≤ (M:ℝ)*M+M := by exact_mod_cast S.upperSquare
  exact (abs_sub_le _ (n:ℝ) _).trans (add_le_add
    (by rw [abs_le,pow_two]; constructor <;> linarith) (degree S hf g))

end Moments

namespace Moments

theorem factor_square (h : 64 ≤ d) : (82+48*d)^2 ≤ 2^d := by
  induction d,h using Nat.le_induction with
  | base => norm_num
  | succ d h ih =>
    rw [pow_succ 2 d]
    nlinarith

theorem low_mass (hd : 64 ≤ d) (g : Estimates d f) {j : ℕ}
    (hj : 2^d ≤ j) (hi : j ≤ width d) : weight j f ≤ 2*scale d*j := by
  have hp : 0 < j := lt_of_lt_of_le (by positivity) hj
  have e := (abs_le.mp (g.exactCenter j hp hi)).2
  have hs := (factor_square hd).trans hj
  have a : factor d ≤ √(j:ℝ) := by
    have b : (82+48*(d:ℝ))^2 ≤ (j:ℝ) := by exact_mod_cast hs
    have v := Real.sqrt_le_sqrt b
    rw [Real.sqrt_sq (by positivity)] at v
    unfold factor
    linarith
  have m : partialMean (scale d) j ≤ (j:ℝ) := by
    have z : 0 < scale d := by unfold scale;positivity
    unfold partialMean
    apply le_trans (b:=∑ _ ∈ Finset.range j, (1:ℝ))
    · exact Finset.sum_le_sum (fun i _ => (center_bounds (by positivity)).2)
    simp
  have b := mul_le_mul_of_nonneg_left a
    (show (0:ℝ) ≤ scale d * √(j:ℝ) by positivity)
  rw [mul_assoc (scale d:ℝ) (√(j:ℝ)) (√(j:ℝ)),Real.mul_self_sqrt (by positivity)] at b
  have u : (weight j f:ℝ) ≤ 2*scale d*j := by
    linarith only [b,e,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) (scale d))]
  exact_mod_cast u

theorem small_power_error (hd : 64 ≤ d) {m : ℕ} (hm : m ≤ 3) :
    (2:ℝ)^d * (2*(cutoff d:ℝ)^m*error d) ≤ 2*(scale d:ℝ)^(m+2) := by
  let X := (2:ℝ)^d
  let H := 82+48*(d:ℝ)
  have x : 1 ≤ X := one_le_pow₀ (by norm_num)
  have a : 1 ≤ H := by unfold H; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have p : 0 < H := by linarith only [a]
  have q : 0 < X := by linarith only [x]
  have b : H^2 ≤ X := by unfold H X; exact_mod_cast factor_square hd
  have v : H^(m+2) ≤ X^3 := by
    refine (pow_le_pow_right₀ a (by omega : m+2 ≤ 6)).trans ?_
    rw [show (6:ℕ)=2*3 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) b 3
  have se : (scale d:ℝ) = X^8 := by
    unfold scale X
    rw [mul_comm 8 d,pow_mul]
    push_cast
    rfl
  have te : (cutoff d:ℝ) = X^8*H := by
    unfold cutoff H
    push_cast
    rw [se]
  have u : √(cutoff d:ℝ) ≤ X^4*H := by
    rw [Real.sqrt_le_left (by positivity),te,mul_pow,← pow_mul X 4 2,show (4:ℕ)*2=8 by decide]
    exact mul_le_mul_of_nonneg_left (by nlinarith : H ≤ H^2) (by positivity)
  have w : factor d ≤ H := by unfold factor H; linarith
  have y : error d ≤ X^8*(X^4*H)*H := by
    unfold error
    rw [se]
    exact mul_le_mul (mul_le_mul_of_nonneg_left u (by positivity)) w
      (by unfold factor; positivity) (by positivity)
  rw [te,se]
  change X * _ ≤ _
  calc
    _ ≤ X * (2*(X^8*H)^m*(X^8*(X^4*H)*H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y (by positivity)) q.le
    _ = 2 * (X^8)^m * X^13 * H^(m+2) := by rw [mul_pow,pow_add]; ring
    _ ≤ 2 * (X^8)^m * X^13 * X^3 := mul_le_mul_of_nonneg_left v (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem relative (hd : 64 ≤ d) (g : Estimates d f) {m : ℕ} (hm : m ≤ 3) :
    (2:ℝ)^d * |empirical m (cutoff d) f - expected m (cutoff d) (scale d)| ≤
      2*(scale d:ℝ)^(m+2) :=
  (mul_le_mul_of_nonneg_left (power m hd g) (by positivity)).trans (small_power_error hd hm)

end Moments

namespace Moments

theorem decay {u : ℝ} (h : 0 < u) {m : ℕ} (hm : m ≤ 3) :
    u^m * center u ≤ 2 * 12^m * exp (-(u/4)) := by
  have a := add_one_le_exp (u/2)
  have b := exp_le_one_iff.mpr (by linarith : -u/2 ≤ 0)
  have c : center u ≤ 2 * exp (-u/2) := by
    have z := exp_lt_one_iff.mpr (neg_neg_of_pos h)
    apply (div_le_iff₀ (by linarith : 0 < 1-exp (-u))).mpr
    have j := mul_le_mul_of_nonneg_right (show u ≤ 2*(exp (u/2)-exp (-u/2)) by
      linarith only [a,b]) (exp_pos (-u)).le
    rw [mul_assoc 2,sub_mul,← exp_add,show u/2+ -u = -u/2 by ring] at j
    linarith only [j]
  have t : (u/12)^m ≤ exp (u/4) := by
    have e := add_one_le_exp (u/12)
    apply le_trans (pow_le_pow_left₀ (by positivity) (show u/12 ≤ exp (u/12) by linarith) m)
    have z := pow_le_pow_right₀ (by linarith : 1 ≤ exp (u/12)) hm
    rw [← exp_nat_mul _ 3] at z
    norm_num at z
    rwa [show u/4 = 3*(u/12) by ring]
  rw [div_pow,div_le_iff₀ (by positivity)] at t
  have w := mul_le_mul t c (center_bounds h).1 (by positivity)
  rw [show -(u/4) = u/4 + (-u/2) by ring,exp_add]
  linarith only [w]

theorem expected_upper (T : ℕ) (hL : 0 < L) {m : ℕ} (hm : m ≤ 3) :
    expected m T L ≤ 8*12^m*(L:ℝ)^(m+2) := by
  have hp : (0:ℝ) < L := by positivity
  let c := (L:ℝ)^(m+1)*(2*12^m)
  have y : 0 ≤ c := by unfold c; positivity
  let q := fun i : ℕ => exp (-(((i:ℝ)+1)/(4*L)))
  have a : ∑ i ∈ Finset.range T, q i ≤ (4:ℝ)*L := by
    have z := geom_identity (4*L) T
    have e : (∑ i : Fin T, exp (-freq (4*L) i)) = ∑ i ∈ Finset.range T, q i := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [freq,part,q]
    rw [e] at z
    push_cast at z
    have nn : 0 ≤ ∑ i ∈ Finset.range T, q i :=
      Finset.sum_nonneg fun i _ => (exp_pos _).le
    have t := mul_le_mul_of_nonneg_right (add_one_le_exp (1/(4*L:ℝ))) nn
    have w : 1/(4*L:ℝ)*(∑ i ∈ Finset.range T, q i) ≤ 1 := by
      linarith only [z,t,exp_pos (-((T:ℝ)/(4*L)))]
    rwa [one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ)<4*L),mul_one] at w
  calc
    _ ≤ ∑ i ∈ Finset.range T,c*q i := by
      apply Finset.sum_le_sum
      intro i _
      have u := decay (by positivity : (0:ℝ)<((i:ℝ)+1)/L) hm
      rw [div_div, mul_comm (L:ℝ) 4] at u
      have v := mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ (L:ℝ)^(m+1) by positivity)
      rw [div_pow,← mul_assoc,pow_succ, mul_right_comm _ (L:ℝ),
        mul_div_cancel₀ _ (by positivity)] at v
      unfold c q
      rw [pow_succ]
      linarith only [v]
    _ ≤ c*(4*L) := by rw [← Finset.mul_sum];exact mul_le_mul_of_nonneg_left a y
    _ = _ := by unfold c; rw [pow_add,pow_succ];ring

theorem moment_bound (hd : 64 ≤ d) (g : Estimates d f) {m : ℕ} (hm : m ≤ 3) :
    empirical m (cutoff d) f ≤ (8*12^m+2)*(scale d:ℝ)^(m+2) := by
  have a := relative hd g hm
  have v := (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans a
  have p := expected_upper (cutoff d) (by unfold scale;positivity : 0 < scale d) hm
  linarith only [(abs_le.mp v).2,p]

end Moments

namespace Moments

theorem low_quadratic (hd : 64 ≤ d) (g : Estimates d f) {j : ℕ}
    (hj : 2^d ≤ j) (hi : j ≤ width d) :
    empirical 1 j f ≤ 2*(scale d:ℝ)*j^2 := by
  have v : (weight j f:ℝ) ≤ 2*(scale d:ℝ)*j := by exact_mod_cast low_mass hd g hj hi
  calc
    _ ≤ (j:ℝ)*weight j f := by
      rw [weight_eq,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i h
      have a : (i:ℝ)+1 ≤ j := by exact_mod_cast (Finset.mem_range.mp h : i+1 ≤ j)
      rw [show 1+1=2 by decide,pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_right a (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) j)]

theorem high_error (hd : 64 ≤ d) (g : Estimates d f) {j : ℕ}
    (hj : 2^d ≤ j) (hi : j ≤ width d) :
    |(empirical 1 (cutoff d) f - empirical 1 j f) - expected 1 (cutoff d) (scale d)| ≤
      2*(scale d:ℝ)^3/2^d + 2*scale d*j^2 := by
  have h := relative hd g (show 1≤3 by decide)
  rw [mul_comm,← le_div_iff₀ (by positivity : (0:ℝ) < 2^d)] at h
  have v := low_quadratic hd g hj hi
  have e : 0 ≤ empirical 1 j f := Finset.sum_nonneg fun _ _ => by positivity
  rw [sub_right_comm]
  exact (abs_sub _ _).trans (add_le_add h (by rwa [abs_of_nonneg e]))

theorem high_floor (S : Sampling d n M) (hf : Profile n f) (g : Estimates d f)
    {j : ℕ} (hj : 128*j ≤ scale d) :
    (scale d:ℝ)^3 ≤ 4096*(empirical 1 (cutoff d) f - empirical 1 j f) := by
  let L := scale d
  let r := L/128
  have hL : 0<L := by unfold L scale;positivity
  have hr : 2^d ≤ r := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<128)).mpr
    have a : 2^(d+7) ≤ L := Nat.pow_le_pow_right (by decide) (by have := S.big; omega : d+7 ≤ 8*d)
    rw [pow_add] at a
    exact a
  have rl : r ≤ cutoff d := by
    have a := Nat.div_le_self L 128
    exact a.trans (Nat.le_mul_of_pos_right _ (by omega : 0<82+48*d))
  have low := low_mass S.big g hr (rl.trans (range_cut S.big).2)
  have l : 128*r ≤ L := Nat.mul_div_le _ _
  have small : 64*weight r f ≤ L^2 := by
    nlinarith only [Nat.mul_le_mul_left L l,low]
  have full : weight (cutoff d) f = n := by
    have eq := hf.2.2
    unfold weight at *
    rcases le_total n (cutoff d) with hn|hn
    · rw [Divisor.extend _ hn (by intro i hi;rw [hf.2.1 i hi,mul_zero])]
      exact eq
    · rw [Divisor.extend _ hn (by intro i hi;rw [outside g i hi,mul_zero])] at eq
      exact eq
  have hq : L^2 + 32*weight r f ≤ 32*weight (cutoff d) f := by
    have w : L^2 ≤ 16*n := S.banded.1
    omega
  have q : (L:ℝ)^2 + 32*weight r f ≤ (32:ℝ)*weight (cutoff d) f := by exact_mod_cast hq
  have v : (L:ℝ)*(weight (cutoff d) f - (weight r f:ℝ)) ≤
      128*(empirical 1 (cutoff d) f - empirical 1 r f) := by
    rw [weight_eq,weight_eq]
    unfold empirical
    rw [← Finset.sum_range_add_sum_Ico _ rl, add_sub_cancel_left,
        ← Finset.sum_range_add_sum_Ico (fun i : ℕ => ((i:ℝ)+1)^(1+1)*f (i+1)) rl,
        add_sub_cancel_left,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have a : (L:ℝ) ≤ 128*((i:ℝ)+1) := by
      have b := (Finset.mem_Ico.mp hi).1
      have e : L < (i+1)*128 := (Nat.div_lt_iff_lt_mul (by decide : 0<128)).mp
        (show r < i+1 by omega)
      exact_mod_cast (show L ≤ 128*(i+1) by omega)
    rw [show (1:ℕ)+1=2 by decide,pow_two]
    linarith only [mul_le_mul_of_nonneg_right a (by positivity :
      (0:ℝ) ≤ ((i:ℝ)+1)*f (i+1))]
  have b : empirical 1 j f ≤ empirical 1 r f := by
    have w : j ≤ r := (Nat.le_div_iff_mul_le (by decide : 0<128)).mpr (by omega)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono w) (by intros; positivity)
  change (L:ℝ)^3 ≤ _
  linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) L),v,b]

end Moments

end OPAC038.Tilt
