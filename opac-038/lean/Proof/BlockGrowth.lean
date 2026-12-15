import GapScales

/-!
The actual multiplicity rule for a = 4/5. Logarithmic initial block, nearest
positive odd first increment with ties down, and ceilings until the first crossing.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Tilt

namespace Growth
open Sweep
variable {u n M p r : ℕ}

def step (M : ℕ) : ℝ := (log (M:ℝ))^(-(1/3:ℝ))

theorem log_large (h : 4096 ≤ u) (S : Sampling (index u) n M) :
    (400:ℝ)^3 ≤ log (M:ℝ) := by
  let j := 8*index u-3
  have b : (2:ℝ)^j ≤ M := by exact_mod_cast (size_bracket S).1
  have jbound : (128000000:ℝ) ≤ j := by
    exact_mod_cast (show 128000000 ≤ j by unfold j index;omega)
  have m := log_le_log (by positivity) b
  rw [log_pow] at m
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at a
  have w : (400:ℝ)^3 ≤ log (M:ℝ) := by
    linarith only [m,jbound,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) j)]
  exact w

theorem step_small (h : 4096 ≤ u) (S : Sampling (index u) n M) :
    0 < step M ∧ step M ≤ 1/400 := by
  have w := log_large h S
  have t : 0 < log (M:ℝ) := lt_of_lt_of_le (by norm_num) w
  have c : 400 ≤ (log (M:ℝ))^((1:ℝ)/3) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [← rpow_mul_natCast t.le,show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,rpow_one]
    exact w
  rw [step,rpow_neg t.le,← one_div]
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) c⟩

theorem last_step (big : 2^24 ≤ M) (small : step M ≤ 1/400)
    (below : 25*p^2 ≤ 16*M) (jump : (r:ℝ) ≤ p + step M * p + 2) :
    200*r^2 ≤ 129*M := by
  have a : 400*r ≤ 401*p+800 := by
    have b := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) p)
    exact_mod_cast (show 400*(r:ℝ) ≤ 401*p+800 by linarith only [b,jump])
  have q : 4096*p ≤ M := by
    by_cases g : 4096 ≤ p
    · nlinarith only [below,Nat.mul_le_mul_right p g]
    · omega
  have z := Nat.pow_le_pow_left a 2
  nlinarith only [z,below,q,big]

end Growth

namespace Growth
open Sweep
variable {u n M : ℕ}
def firstSize (M : ℕ) := √(M:ℝ) / (log (M:ℝ))^5
def firstIndex (M : ℕ) := Nat.log 2 ⌊firstSize M⌋₊

theorem first_bounds (h : 4096 ≤ u) (S : Sampling (index u) n M) :
    (2:ℝ)^(firstIndex M) ≤ firstSize M ∧ firstSize M < (2:ℝ)^(firstIndex M + 1) ∧
      25*(2^(firstIndex M))^2 < 16*M := by
  let T := log (M:ℝ)
  have hw : 400^3 ≤ T := log_large h S
  have p : 0 < T := by linarith
  have big := big_M S
  have m : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have w : T ≤ exp (T/10) := by
    have g := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ T/20)
      (show T/20 ≤ exp (T/20) by linarith [add_one_le_exp (T/20)]) 2
    rw [← exp_nat_mul] at g
    norm_num at g
    rw [show 2*(T/20) = T/10 by ring] at g
    linarith only [g,mul_le_mul_of_nonneg_right hw p.le,p]
  have t := pow_le_pow_left₀ p.le w 10
  rw [← exp_nat_mul,show (↑(10:ℕ):ℝ)*(T/10) = log (M:ℝ) by unfold T;push_cast;ring,exp_log m] at t
  have lo : 1 ≤ firstSize M := by
    change (1:ℝ) ≤ √(M:ℝ)/T^5
    rw [le_div_iff₀ (by positivity),one_mul]
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [← pow_mul,sq_sqrt m.le]
    exact t
  have a : (2:ℝ)^(firstIndex M) ≤ firstSize M :=
    (show (2:ℝ)^(firstIndex M) ≤ ⌊firstSize M⌋₊ by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr lo).ne').trans
      (Nat.floor_le (by linarith))
  refine ⟨a,?_,?_⟩
  · have e := Nat.lt_pow_succ_log_self (by decide : 1<2) ⌊firstSize M⌋₊
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast e)
  · have q : 2 ≤ T^5 := by
      have k := pow_le_pow_right₀ (by linarith : 1 ≤ T) (by decide : 1 ≤ 5)
      rw [pow_one] at k
      linarith
    have b : (2:ℝ)^(firstIndex M) * 2 ≤ √(M:ℝ) :=
      (mul_le_mul_of_nonneg_left q (by positivity)).trans ((le_div_iff₀ (by positivity)).mp a)
    have v := pow_le_pow_left₀ (by positivity) b 2
    rw [sq_sqrt m.le,mul_pow] at v
    exact_mod_cast (show 25*((2:ℝ)^(firstIndex M))^2 < 16*M by linarith only [v,m])

end Growth

namespace Growth
open Sweep
variable {u M p : ℕ}

def nextOdd (x : ℝ) := 2*⌈(x-2)/2⌉₊ + 1

theorem odd_bounds {x : ℝ} (p : 0 < x) :
    nextOdd x % 2 = 1 ∧ (nextOdd x:ℝ) - 1 < x ∧ x ≤ (nextOdd x:ℝ)+1 := by
  unfold nextOdd
  refine ⟨by omega,?_,?_⟩
  · push_cast
    by_cases a : 0 ≤ (x-2)/2
    · linarith only [Nat.ceil_lt_add_one a]
    · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge a),Nat.cast_zero];linarith
  · push_cast
    linarith only [Nat.le_ceil ((x-2)/2)]

/-- The tail starts after the first odd increment. -/
inductive Tail (M : ℕ) : ℕ → List ℕ → Prop
  | stop (p : ℕ) (h : 16*M ≤ 25*p^2) : Tail M p []
  | more (p : ℕ) (t : List ℕ) (h : 25*p^2 < 16*M)
    (g : Tail M (p+⌈step M*p⌉₊) t) : Tail M p (⌈step M*p⌉₊ :: t)

theorem finish {p : ℕ} (big : 2^24 ≤ M) (sv : 0 < step M) (v : step M ≤ 1/400)
    (pos : 0 < p) (safe : 200*p^2 ≤ 129*M) :
    ∃ t, Tail M p t ∧ (∀ i ∈ t, 1 ≤ i) ∧
      16*M ≤ 25*(p+t.sum)^2 ∧ 200*(p+t.sum)^2 ≤ 129*M := by
  by_cases h : 16*M ≤ 25*p^2
  · exact ⟨[],.stop p h,by simp,by simpa using h,by simpa using safe⟩
  let j := ⌈step M*p⌉₊
  have c : 0 < step M*p := by positivity
  have jp : 0 < j := Nat.ceil_pos.mpr c
  have n : 200*(p+j)^2 ≤ 129*M := by
    apply last_step big v (le_of_not_ge h)
    unfold j
    push_cast
    linarith only [Nat.ceil_lt_add_one c.le]
  obtain ⟨t,a,b,l,w⟩ := finish big sv v (by omega : 0 < p+j) n
  refine ⟨j::t,.more _ _ (lt_of_not_ge h) a,?_,?_,?_⟩
  · simpa using (show (1 ≤ j ∧ ∀ i ∈ t, 1 ≤ i) from ⟨jp,b⟩)
  · rw [List.sum_cons,← Nat.add_assoc];exact l
  · rw [List.sum_cons,← Nat.add_assoc];exact w
termination_by M-p
decreasing_by
  have pp := Nat.le_self_pow (by decide : 2≠0) p
  omega

def second (M : ℕ) := nextOdd (step M * ↑(2^firstIndex M : ℕ))

structure Recipe (M : ℕ) (t : List ℕ) : Prop where
  follows : Tail M (2^firstIndex M+second M) t
  pos : ∀ i ∈ t, 1 ≤ i
  lower : 16*M ≤ 25*(2^firstIndex M+second M+t.sum)^2
  upper : 200*(2^firstIndex M+second M+t.sum)^2 ≤ 129*M

theorem recipe {n : ℕ} (h : 4096 ≤ u) (S : Sampling (index u) n M) :
    ∃ t, Recipe M t := by
  obtain ⟨sv,v⟩ := step_small h S
  have big := big_M S
  have low := (first_bounds h S).2.2
  have e := (odd_bounds (show 0 < step M * ↑(2^firstIndex M : ℕ) by positivity)).2.1
  have b : 200*(2^firstIndex M + second M)^2 ≤ 129*M := by
    apply last_step big v low.le
    rw [Nat.cast_add,second]
    linarith only [e]
  obtain ⟨t,a,g,l,q⟩ := finish big sv v (by positivity : 0 < 2^firstIndex M + second M) b
  exact ⟨t,a,g,l,q⟩

end Growth

end OPAC038.Tilt
