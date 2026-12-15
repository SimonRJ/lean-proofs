import GapScales

/-!
Interblock Weyl payment with a strictly positive uniform coefficient on both
error terms. No exclusion of roots of unity is made.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Tilt

namespace Sweep
open Arc Comparison Chord
variable {d u n M K s r : ℕ} {t b R : ℝ} {f : ℕ → ℕ} {S : ℕ → ℂ}

def bandTrace (S : ℕ → ℂ) (s : ℕ) (R : ℝ) : Prop :=
  ∀ k ∈ Ico (2*s) (4*s), ‖S k‖ ≤ 2*R

theorem term_nonneg (z : C) {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    0 ≤ term z q f S k := by
  unfold term
  have := Kernel.nonneg z k
  positivity

theorem band_payment (z : C) (g : Estimates d f) (hs : 2^d ≤ s) (le : s ≤ scale d)
    (cut : 4*s ≤ K) (p : 0 < t) (hi : (s:ℝ)*t ≤ 1) (ref : reference S K r)
    (band : bandTrace S s R) :
    amp^2*scale d*(level s z.val)^2 ≤ 262144*R^2 * deficit z (exp (-t)) f S K := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) hs
  have a := g.angular z s hs le
  have v : 0 < amp := by unfold amp;positivity
  have b : 4*amp*(∑ k ∈ Ico (2*s) (4*s), (f k:ℝ)*(D z.val k)^2) ≤
      deficit z (exp (-t)) f S K * (2*(2*R)^2) := by
    unfold deficit
    have e : ∑ i ∈ range K, term z (exp (-t)) f S (i+1) =
        ∑ k ∈ Ico 1 (K+1), term z (exp (-t)) f S k := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      simp only [add_comm 1]
    rw [e,Finset.mul_sum,Finset.sum_mul]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (show Ico (2*s) (4*s) ⊆ Ico 1 (K+1) by
        intro k hk; simp only [mem_Ico] at *; omega)
      (fun k _ _ => mul_nonneg (term_nonneg z (exp_pos _).le k) (by positivity)))
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨lower,upper⟩ := mem_Ico.mp hk
    have m : 4*amp ≤ exp (-t)^k := by
      have kl : (k:ℝ) ≤ 4*s := by exact_mod_cast upper.le
      rw [← exp_nat_mul,amp, show 4*(exp (-4)/4) = exp (-4) by ring]
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right kl p.le,hi]
    have w := term_le (f:=f) z (exp_pos (-t)).le
      (ref k (by omega) (by omega)).1 (band k hk)
    rw [removed,if_neg (by omega : k ≠ 1)] at w
    refine le_trans ?_ w
    have h := mul_le_mul_of_nonneg_right m
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (f k)) (Kernel.nonneg z k))
    unfold Kernel.dist2 at *
    linarith only [h]
  linarith only [b,mul_le_mul_of_nonneg_left a v.le]

end Sweep

namespace Sweep
open Arc Chord Comparison

def V (z : C) (δ : ℝ) := log (1+‖z.val-1‖^2/δ^2)
def U (z : C) (δ : ℝ) := min 1 (‖z.val-1‖^2/δ^2)

variable {b t δ : ℝ} {s : ℕ}

theorem V_le (z : C) (pos : 0 < b) (small : b ≤ 1/2) (cap : b ≤ 2*δ) :
    V z δ ≤ 16*weylLog z (exp (-b)) := by
  have pd : 0 < δ := by linarith
  have lp : exp (-b) < 1 := exp_lt_one_iff.mpr (by linarith)
  have ep : 1/2 ≤ exp (-b) := by linarith [add_one_le_exp (-b)]
  have p := sub_pos.mpr lp
  have w : (1-exp (-b))^2 ≤ 8*exp (-b)*δ^2 := by
    have v := pow_le_pow_left₀ p.le (by linarith [add_one_le_exp (-b)] :
      1-exp (-b) ≤ 2*δ) 2
    linarith only [v,mul_le_mul_of_nonneg_right ep (sq_nonneg δ)]
  let a := exp (-b)/(1-exp (-b))^2 * ‖z.val-1‖^2
  have h : 0 ≤ a := by unfold a; positivity
  have u : ‖z.val-1‖^2/δ^2 ≤ 8*a := by
    unfold a
    rw [← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg ‖z.val-1‖)]
  have e : 1+‖z.val-1‖^2/δ^2 ≤ (1+a)^8 := by
    have k := one_add_mul_le_pow (by linarith : -2 ≤ a) 8
    norm_num at k
    exact (add_le_add_left u 1).trans k
  have v := log_le_log (by positivity) e
  rw [log_pow] at v
  have m := weyl_eq z (exp_pos (-b)).le lp
  rw [Kernel.gain,Kernel.dist2,D,pow_one] at m
  change 2 * weylLog z (exp (-b)) = log (1+a) at m
  unfold V
  push_cast at v
  linarith only [m,v]

theorem U_le (z : C) (pd : 0 < δ) (cap : t ≤ 2*δ) (lo : 1/2 ≤ (s:ℝ)*t) :
    U z δ ≤ 16 * (level s z.val)^2 := by
  unfold level
  rcases le_total 1 ((s:ℝ)*‖z.val-1‖) with u|u
  · rw [min_eq_left u]
    exact (min_le_left _ _).trans (by norm_num)
  · rw [min_eq_right u]
    apply (min_le_right _ _).trans
    rw [div_le_iff₀ (by positivity)]
    have a : 1 ≤ 4*(s:ℝ)*δ := by
      linarith only [lo,mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) s)]
    have q := pow_le_pow_left₀ zero_le_one a 2
    linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg ‖z.val-1‖)]

end Sweep

namespace Sweep
open Arc Chord Comparison
variable {d u n M K s r : ℕ} {t b δ R : ℝ} {f : ℕ → ℕ} {S : ℕ → ℂ}

def surplus (z : C) (δ : ℝ) (M : ℕ) (R : ℝ) :=
  (V z δ + M/R^2 * U z δ) / 10^16

theorem band_surplus (z : C) (cal : 7*M ≤ 10*scale d) (g : Estimates d f)
    (hs : 2^d ≤ s) (le : s ≤ scale d) (cut : 4*s ≤ K)
    (p : 0 < t) (hi : (s:ℝ)*t ≤ 1) (lo : 1/2 ≤ (s:ℝ)*t)
    (ref : reference S K r) (band : bandTrace S s R)
    (pd : 0 < δ) (cap : t ≤ 2*δ) (pr : 0 < R) :
    M/R^2 * U z δ ≤ 7000000000000 * deficit z (exp (-t)) f S K := by
  have a := band_payment z g hs le cut p hi ref band
  have v := pow_le_pow_left₀ (by norm_num) amp_floor 2
  have c : 7*(M:ℝ) ≤ 10*(scale d:ℝ) := by exact_mod_cast cal
  have w := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) (scale d))) (sq_nonneg (level s z.val))
  have m := mul_le_mul_of_nonneg_right c (sq_nonneg (level s z.val))
  have t' := mul_le_mul_of_nonneg_left (U_le z pd cap lo) (Nat.cast_nonneg (α:=ℝ) M)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [a,w,m,t',mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (sq_nonneg (level s z.val))]

theorem surplus_bound (z : C) (pos : 0 < b) (small : b ≤ 1/2)
    (cap : b ≤ 2*δ) (loss : ℝ)
    (main : 102/100*weylLog z (exp (-b)) ≤ loss)
    (extra : M/R^2 * U z δ ≤ 7000000000000 * loss) :
    weylLog z (exp (-b)) + surplus z δ M R ≤ loss := by
  have a := gain_nonneg z (exp_pos (-b)).le
  rw [← weyl_eq z (exp_pos (-b)).le (exp_lt_one_iff.mpr (by linarith))] at a
  unfold surplus
  linarith only [a,main,extra,V_le z pos small cap]

end Sweep

namespace Sweep
open Arc Chord Comparison
variable {u n M r : ℕ} {f : ℕ → ℕ}

def Paid (M : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ), 0 < r → 200*r^2 ≤ 129*M →
  ∀ (x t b R : ℝ) (z : C) (S : ℕ → ℂ), -(2:ℝ)/3 ≤ x → x ≤ -(1:ℝ)/3 →
    (M:ℝ)^x ≤ 2*t → t ≤ 2*(M:ℝ)^x → 999*t ≤ 1000*b → b ≤ 2*(M:ℝ)^x →
    0 < R → reference S (standard M) r → bandTrace S (bandIndex t) R →
    weylLog z (exp (-b)) + surplus z ((M:ℝ)^x) M R ≤ deficit z (exp (-t)) f S (standard M)

theorem paid (h : 64 ≤ u) (S : Sampling (index u) n M) (prof : Profile n f)
    (g : reject (index u) f = false) : Paid M f := by
  intro r hr rank x t b R z T xl xh lo hi sep cap pr ref band
  have a := estimates S f prof (Bool.or_eq_false_iff.mp g).1
  have cal := calibrated_upper S prof a
  have c := radial S (standard_gap (big_M S) xl xh lo hi)
  obtain ⟨hk,hK⟩ := cutoffs S (standard_range (big_M S))
  obtain ⟨p,tiny⟩ := gap_size S.big c
  obtain ⟨lp,diff⟩ := nearby S.big c sep
  obtain ⟨hs,le,cut,lw,up⟩ := band_fit h c hk hK
  have pd : 0 < (M:ℝ)^x := by linarith only [p,hi]
  apply surplus_bound z (by linarith) (by linarith only [lo,tiny,cap]) cap
  · exact pays h z (radius_fit S.big c) hk hK g (exp_pos _).le lp diff cal rank hr ref
  · exact band_surplus z cal a hs le cut p up lw ref band pd hi pr

end Sweep

end OPAC038.Tilt
