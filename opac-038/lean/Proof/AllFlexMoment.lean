import AllFlexMomentCore

/-! The moment bounds need only the lower bound on the tilt. Increasing
the scale above the lower endpoint improves the square-root error. -/
noncomputable section
open Finset Real
namespace OPAC038.Tilt.Flex
open Singletons

namespace Moments
open OPAC038.Tilt.Moments (diff empirical expected abel factor_square expected_upper)
variable (σ : ScaleData) {d n M : ℕ} {f : ℕ → ℕ}

theorem low_mass (hd : 64 ≤ d) (g : Estimates σ d f) {j : ℕ}
    (hj : 2^d ≤ j) (hi : j ≤ width σ d) : weight j f ≤ 2*σ.scale d*j := by
  have hp : 0 < j := lt_of_lt_of_le (by positivity) hj
  have e := (abs_le.mp (g.exactCenter j hp hi)).2
  have hs := (factor_square hd).trans hj
  have a : factor d ≤ √(j:ℝ) := by
    have b : (82+48*(d:ℝ))^2 ≤ (j:ℝ) := by exact_mod_cast hs
    have v := Real.sqrt_le_sqrt b
    rw [Real.sqrt_sq (by positivity)] at v
    unfold factor
    linarith
  have m : partialMean (σ.scale d) j ≤ (j:ℝ) := by
    have z : 0 < σ.scale d := σ.pos d
    unfold partialMean
    apply le_trans (b:=∑ _ ∈ Finset.range j, (1:ℝ))
    · exact Finset.sum_le_sum (fun i _ => (center_bounds (by positivity)).2)
    simp
  have b := mul_le_mul_of_nonneg_left a
    (show (0:ℝ) ≤ σ.scale d * √(j:ℝ) by positivity)
  rw [mul_assoc (σ.scale d:ℝ) (√(j:ℝ)) (√(j:ℝ)),Real.mul_self_sqrt (by positivity)] at b
  have u : (weight j f:ℝ) ≤ 2*σ.scale d*j := by
    linarith only [b,e,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) (σ.scale d))]
  exact_mod_cast u

theorem small_power_error (hd : 64 ≤ d) {m : ℕ} (hm : m ≤ 3) :
    (2:ℝ)^d * (2*(cutoff σ d:ℝ)^m*error σ d) ≤ 2*(σ.scale d:ℝ)^(m+2) := by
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

  let S := (σ.scale d:ℝ)
  have sp : 0 < S := by unfold S;exact_mod_cast σ.pos d
  have se : X^8 ≤ S := by
    unfold S X
    have e := σ.low d
    rw [mul_comm 8 d,pow_mul] at e
    exact_mod_cast e
  have te : (cutoff σ d:ℝ) = S*H := by unfold cutoff H S;push_cast;rfl
  have u : √(cutoff σ d:ℝ) ≤ √S*H := by
    rw [te,Real.sqrt_mul sp.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_left p.le |>.mpr
      (le_self_pow₀ a (by decide))) (sqrt_nonneg _)
  have w : factor d ≤ H := by unfold factor H; linarith
  have y : error σ d ≤ S*(√S*H)*H := by
    unfold error
    exact mul_le_mul (mul_le_mul_of_nonneg_left u sp.le) w
      (by unfold factor; positivity) (by positivity)
  have xy : X^4*√S ≤ S := by
    have z : X^4 ≤ √S := by
      rw [Real.le_sqrt (by positivity) sp.le,← pow_mul]
      exact se
    exact (mul_le_mul_of_nonneg_right z (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt sp.le)
  rw [te]
  change X * _ ≤ 2*S^(m+2)
  calc
    _ ≤ X * (2*(S*H)^m*(S*(√S*H)*H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y (by positivity)) q.le
    _ = 2*S^m*S*√S*X * H^(m+2) := by rw [mul_pow,pow_add]; ring
    _ ≤ 2*S^m*S*√S*X * X^3 := mul_le_mul_of_nonneg_left v (by positivity)
    _ = 2*S^m*S*(X^4*√S) := by ring
    _ ≤ 2*S^m*S*S := mul_le_mul_of_nonneg_left xy (by positivity)
    _ = _ := by rw [pow_add];ring

theorem relative (hd : 64 ≤ d) (g : Estimates σ d f) {m : ℕ} (hm : m ≤ 3) :
    (2:ℝ)^d * |empirical m (cutoff σ d) f - expected m (cutoff σ d) (σ.scale d)| ≤
      2*(σ.scale d:ℝ)^(m+2) :=
  (mul_le_mul_of_nonneg_left (power σ m hd g) (by positivity)).trans (small_power_error σ hd hm)

theorem moment_bound (hd : 64 ≤ d) (g : Estimates σ d f) {m : ℕ} (hm : m ≤ 3) :
    empirical m (cutoff σ d) f ≤ (8*12^m+2)*(σ.scale d:ℝ)^(m+2) := by
  have a := relative σ hd g hm
  have v := (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans a
  have p := expected_upper (cutoff σ d) (σ.pos d) hm
  linarith only [(abs_le.mp v).2,p]

theorem low_quadratic (hd : 64 ≤ d) (g : Estimates σ d f) {j : ℕ}
    (hj : 2^d ≤ j) (hi : j ≤ width σ d) :
    empirical 1 j f ≤ 2*(σ.scale d:ℝ)*j^2 := by
  have v : (weight j f:ℝ) ≤ 2*(σ.scale d:ℝ)*j := by exact_mod_cast low_mass σ hd g hj hi
  calc
    _ ≤ (j:ℝ)*weight j f := by
      rw [weight_eq,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i h
      have a : (i:ℝ)+1 ≤ j := by exact_mod_cast (Finset.mem_range.mp h : i+1 ≤ j)
      rw [show 1+1=2 by decide,pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_right a (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) j)]

theorem high_error (hd : 64 ≤ d) (g : Estimates σ d f) {j : ℕ}
    (hj : 2^d ≤ j) (hi : j ≤ width σ d) :
    |(empirical 1 (cutoff σ d) f - empirical 1 j f) - expected 1 (cutoff σ d) (σ.scale d)| ≤
      2*(σ.scale d:ℝ)^3/2^d + 2*σ.scale d*j^2 := by
  have h := relative σ hd g (show 1≤3 by decide)
  rw [mul_comm,← le_div_iff₀ (by positivity : (0:ℝ) < 2^d)] at h
  have v := low_quadratic σ hd g hj hi
  have e : 0 ≤ empirical 1 j f := Finset.sum_nonneg fun _ _ => by positivity
  rw [sub_right_comm]
  exact (abs_sub _ _).trans (add_le_add h (by rwa [abs_of_nonneg e]))

theorem high_floor (S : Sampling σ d n M) (hf : Profile n f) (g : Estimates σ d f)
    {j : ℕ} (hj : 128*j ≤ σ.scale d) :
    (σ.scale d:ℝ)^3 ≤ 4096*(empirical 1 (cutoff σ d) f - empirical 1 j f) := by
  let L := σ.scale d
  let r := L/128
  have hL : 0<L := σ.pos d
  have hr : 2^d ≤ r := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<128)).mpr
    have a : 2^(d+7) ≤ L := (Nat.pow_le_pow_right (by decide) (by have := S.big; omega : d+7 ≤ 8*d)).trans (σ.low d)
    rw [pow_add] at a
    exact a
  have rl : r ≤ cutoff σ d := by
    have a := Nat.div_le_self L 128
    exact a.trans (Nat.le_mul_of_pos_right _ (by omega : 0<82+48*d))
  have low := low_mass σ S.big g hr (rl.trans (range_cut σ S.big).2)
  have l : 128*r ≤ L := Nat.mul_div_le _ _
  have small : 64*weight r f ≤ L^2 := by
    nlinarith only [Nat.mul_le_mul_left L l,low]
  have full : weight (cutoff σ d) f = n := by
    have eq := hf.2.2
    unfold weight at *
    rcases le_total n (cutoff σ d) with hn|hn
    · rw [Divisor.extend _ hn (by intro i hi;rw [hf.2.1 i hi,mul_zero])]
      exact eq
    · rw [Divisor.extend _ hn (by intro i hi;rw [outside σ g i hi,mul_zero])] at eq
      exact eq
  have hq : L^2 + 32*weight r f ≤ 32*weight (cutoff σ d) f := by
    have w : L^2 ≤ 16*n := S.banded.1
    omega
  have q : (L:ℝ)^2 + 32*weight r f ≤ (32:ℝ)*weight (cutoff σ d) f := by exact_mod_cast hq
  have v : (L:ℝ)*(weight (cutoff σ d) f - (weight r f:ℝ)) ≤
      128*(empirical 1 (cutoff σ d) f - empirical 1 r f) := by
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


#print axioms small_power_error
#print axioms relative
#print axioms moment_bound
#print axioms high_error
#print axioms high_floor
end Moments
end OPAC038.Tilt.Flex
