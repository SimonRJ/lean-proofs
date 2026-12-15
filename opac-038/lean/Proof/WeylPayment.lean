import JointSelection
import SelectedMoments

/-!
Angular deficits from actual multiplicities, with one singleton removed.
The constants here retain a two percent surplus over the Weyl logarithm.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Tilt

namespace Sweep
variable {d n M L : ℕ} {f : ℕ → ℕ}

theorem half_decay {x : ℝ} (hx : 0 < x) : center x ≤ exp (-(x/2)) := by
  have h : x ≤ exp (x/2) - exp (-(x/2)) := by
    have int : IntervalIntegrable (fun t : ℝ => exp t + exp (-t)) volume 0 (x/2) :=
      (by fun_prop : Continuous (fun t : ℝ => exp t + exp (-t))).intervalIntegrable _ _
    have le := intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ x/2)
      (intervalIntegrable_const (c:=(2:ℝ))) int
      (fun t _ => by linarith only [add_one_le_exp t,add_one_le_exp (-t)])
    have der : ∀ t ∈ Set.uIcc 0 (x/2),
        HasDerivAt (fun s => exp s - exp (-s)) (exp t + exp (-t)) t := by
      intro t _
      simpa using (hasDerivAt_exp t).sub ((hasDerivAt_id' t).neg.exp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der int,
      intervalIntegral.integral_const,smul_eq_mul,neg_zero] at le
    linarith only [le]
  have p : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
  rw [center,div_le_iff₀ (sub_pos.mpr p)]
  have v := mul_le_mul_of_nonneg_right h (exp_pos (-x)).le
  rw [sub_mul,← exp_add,show x/2 + -x = -(x/2) by ring] at v
  linarith only [v]

theorem mean_upper (hL : 0 < L) (T : ℕ) : partialMean L T ≤ 2*(L:ℝ) := by
  let q := fun i : ℕ => exp (-(((i:ℝ)+1)/(2*L)))
  have a : ∑ i ∈ Finset.range T, q i ≤ (2:ℝ)*L := by
    have z := geom_identity (2*L) T
    have e : (∑ i : Fin T, exp (-freq (2*L) i)) = ∑ i ∈ Finset.range T, q i := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [freq,part,q]
    rw [e] at z
    push_cast at z
    have nn : 0 ≤ ∑ i ∈ Finset.range T, q i :=
      Finset.sum_nonneg fun i _ => (exp_pos _).le
    have t := mul_le_mul_of_nonneg_right (add_one_le_exp (1/(2*L:ℝ))) nn
    have w : 1/(2*L:ℝ)*(∑ i ∈ Finset.range T, q i) ≤ 1 := by
      linarith only [z,t,exp_pos (-((T:ℝ)/(2*L)))]
    rwa [one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ)<2*L),mul_one] at w

  apply le_trans _ a
  apply Finset.sum_le_sum
  intro i _
  have e := half_decay (by positivity : (0:ℝ)<((i:ℝ)+1)/L)
  rwa [div_div,mul_comm (L:ℝ) 2] at e

theorem calibrated_upper (S : Sampling d n M) (hf : Profile n f) (g : Estimates d f) :
    7*M ≤ 10*scale d := by
  have cap := (abs_le.mp (Moments.calibrated S hf g)).2
  have hd := S.big
  have pow : (100:ℝ) ≤ 2^d :=
    (by norm_num : (100:ℝ) ≤ 2^7).trans (pow_mono 7 d (by omega))
  have hL : 0 < scale d := by unfold scale;positivity
  have e := Moments.small_power_error hd (m:=0) (by decide)
  norm_num at e
  have t : 0 ≤ Moments.error d := by unfold Moments.error factor;positivity
  have bound := mul_le_mul_of_nonneg_right pow t
  have upper := mul_le_mul_of_nonneg_left (mean_upper hL (Moments.cutoff d))
    (Nat.cast_nonneg (α:=ℝ) (scale d))
  have a : (M:ℝ) ≤ 4*(scale d:ℝ) := by exact_mod_cast S.scaleUpper
  have b : 1000 ≤ scale d := by
    exact (by decide : 1000 ≤ 2^10).trans
      (Nat.pow_le_pow_right (by decide) (by omega : 10 ≤ 8*d))
  have c : (1000:ℝ) ≤ scale d := by exact_mod_cast b
  have r : 7*(M:ℝ) ≤ 10*(scale d:ℝ) := by
    apply le_of_not_gt
    intro u
    have k := pow_lt_pow_left₀ u (by positivity) (by decide : 2 ≠ 0)
    linarith only [upper,k,cap,bound,e,a,
      mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) (scale d))]
  exact_mod_cast r
end Sweep

namespace Sweep
open Arc Comparison

variable {u d n M r K : ℕ} {f : ℕ → ℕ} {p q : ℝ}
def ceiling (r : ℕ) := 101/100*(r:ℝ)

theorem rank_room (cal : 7*M ≤ 10*scale d) (rank : 200*r^2 ≤ 129*M) :
    1000*ceiling r ^ 2 ≤ 940*(scale d:ℝ) := by
  have a : 7*(M:ℝ) ≤ 10*(scale d:ℝ) := by exact_mod_cast cal
  have b : 200*(r:ℝ)^2 ≤ 129*(M:ℝ) := by exact_mod_cast rank
  unfold ceiling
  linarith only [a,b,Nat.cast_nonneg (α:=ℝ) M]

theorem charge (h : 64 ≤ u) (z : C) (hq : radii (index u) q)
    (hk : reach (index u) ≤ K) (hK : 1000*K ≤ scale (index u))
    (g : reject (index u) f = false) (hp : 0 ≤ p) (lp : p < 1)
    (diff : 100*(p/(1-p)^2) ≤ 101*(q/(1-q)^2))
    (cal : 7*M ≤ 10*scale (index u)) (rank : 200*r^2 ≤ 129*M) :
    (102/100*weylLog z p)*(2*ceiling r^2) ≤ chargeSum z q f K := by
  have v := across h z hq hk hK g
  have pos := (conditions h hq hk).1
  have a := mul_le_mul_of_nonneg_right (change_radius z hp pos diff)
    (Nat.cast_nonneg (α:=ℝ) (scale (index u)))
  have b := mul_le_mul_of_nonneg_right (rank_room cal rank) (gain_nonneg z hp)
  rw [← weyl_eq z hp lp] at a b
  linarith only [a,b,v,
    mul_nonneg (gain_nonneg z pos) (Nat.cast_nonneg (α:=ℝ) (scale (index u)))]

/-- Exact multiplicity after removal of the final singleton. -/
def cycles (f : ℕ → ℕ) (k : ℕ) := if k = 1 then f k - 1 else f k

def term (z : C) (q : ℝ) (f : ℕ → ℕ) (S : ℕ → ℂ) (k : ℕ) : ℝ :=
  (cycles f k : ℝ) * q^k * Kernel.dist2 z k / (2*‖S k‖^2)

def deficit (z : C) (q : ℝ) (f : ℕ → ℕ) (S : ℕ → ℂ) (K : ℕ) :=
  ∑ i ∈ range K, term z q f S (i+1)

def reference (S : ℕ → ℂ) (K r : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ K → 0 < ‖S k‖ ∧ ‖S k‖ ≤ ceiling r

theorem term_le {S : ℕ → ℂ} (z : C) (hq : 0 ≤ q) {k : ℕ} {B : ℝ}
    (pos : 0 < ‖S k‖) (le : ‖S k‖ ≤ B) :
    (removed f k:ℝ)*q^k*Kernel.dist2 z k ≤ term z q f S k * (2*B^2) := by
  have nn := Kernel.nonneg z k
  have a : removed f k ≤ cycles f k := by unfold removed cycles;split <;> omega
  have b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a : (removed f k:ℝ) ≤ cycles f k)
      (pow_nonneg hq k)) nn
  refine b.trans ?_
  unfold term
  have p : 0 < 2*‖S k‖^2 := by positivity
  conv_lhs =>
    rw [← div_mul_cancel₀ ((cycles f k:ℝ)*q^k*Kernel.dist2 z k) p.ne']
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le le 2) (by norm_num)) (by positivity)

theorem pays (h : 64 ≤ u) (z : C) (hq : radii (index u) q)
    (hk : reach (index u) ≤ K) (hK : 1000*K ≤ scale (index u))
    (g : reject (index u) f = false) (hp : 0 ≤ p) (lp : p < 1)
    (diff : 100*(p/(1-p)^2) ≤ 101*(q/(1-q)^2))
    (cal : 7*M ≤ 10*scale (index u)) (rank : 200*r^2 ≤ 129*M)
    (hr : 0 < r) {S : ℕ → ℂ} (hs : reference S K r) :
    102/100*weylLog z p ≤ deficit z q f S K := by
  apply le_of_mul_le_mul_right _ (by unfold ceiling;positivity : 0 < 2*ceiling r^2)
  apply le_trans (charge h z hq hk hK g hp lp diff cal rank)
  rw [deficit,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨a,b⟩ := hs (i+1) (by omega) (mem_range.mp hi)
  exact term_le z (conditions h hq hk).1 a b

end Sweep

end OPAC038.Tilt
