import TailClosure

/-!
## Block count at the squared step scale

The ceiling increments in the recipe force geometric growth. Keeping
the logarithm of the available growth ratio gives a vanishing bound
when the number of blocks is multiplied by the squared growth step.
The estimates count the first two blocks as well as the entire tail.
-/
noncomputable section
open Real
namespace OPAC038.Shift
open Tilt Tilt.Growth Tilt.Sweep Tilt.Saddle

variable {M n u : ℕ} {t : List ℕ}

theorem tail_logarithm (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) :
    (t.length:ℝ) * step M ≤ 2 * log (2 * T M^5) := by
  obtain ⟨p,small⟩ := step_small (initial h) S
  obtain ⟨start,_,room₀⟩ := first_room h S
  let R := startBlock M + second M
  have rp : 0 < R := by unfold R;omega
  have a := tail_growth p small (R:=R) g.follows rp
  have c : 0 < T M := by linarith only [large h S]
  have d : (R:ℝ)+t.sum ≤ R*(2*T M^5) := by
    have b := mul_le_mul_of_nonneg_right
      (show (startBlock M:ℝ) ≤ R by exact_mod_cast Nat.le_add_right _ _) (by positivity : 0 ≤ 2*T M^5)
    apply le_trans _ (room₀.trans b)
    simpa only [R,Nat.cast_add] using rank_le g
  have w := log_le_log (by positivity) d
  rw [log_mul (by positivity) (by positivity)] at w
  linarith only [a,w]

theorem block_logarithm (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) (Y : Heights M t) :
    ((plan g Y).ks.length:ℝ) * step M ≤ 2 * log (2 * T M^5) + 2 * step M := by
  have e : (plan g Y).ks = startBlock M :: second M :: t :=
    by simp [Layout.Plan.ks,plan,Y.shape,startBlock]
  rw [e,List.length_cons,List.length_cons]
  push_cast
  linarith only [tail_logarithm h S g]

/-- This bounds the sum of one squared step per block by
    60 / (log M)^(1/6), uniformly in all allowed heights. -/
theorem block_square (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) (Y : Heights M t) :
    ((plan g Y).ks.length:ℝ) * (step M)^2 ≤ 60 / (T M)^((1:ℝ)/6) := by
  let z := (T M)^((1:ℝ)/6)
  have pt : 0 < T M := by linarith only [large h S]
  have pz : 0 < z := by unfold z;positivity
  have zs : z^2 = cube M := by
    unfold z cube
    rw [← rpow_mul_natCast pt.le,show (1:ℝ)/6 * ↑(2:ℕ) = 1/3 by norm_num]
  have lv : log (T M) = 6*log z := by
    rw [show T M = z^6 by
      unfold z
      rw [← rpow_mul_natCast pt.le,show (1:ℝ)/6 * ↑(6:ℕ) = 1 by norm_num,rpow_one],
      log_pow]
    norm_num
  have a := block_logarithm h S g Y
  rw [log_mul (by norm_num) (by positivity),log_pow,lv] at a
  push_cast at a
  have b : ((plan g Y).ks.length:ℝ) * step M ≤ 60*z := by
    linarith only [a,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      Real.log_le_sub_one_of_pos pz,(step_small (initial h) S).2]
  have iz : step M * z^2 = 1 := by rw [zs,(cube_facts (large h S)).2.2]
  have sv := (step_small (initial h) S).1
  apply (le_div_iff₀ pz).mpr
  linarith only [mul_le_mul_of_nonneg_right b (mul_pos sv pz).le,iz]

/-- A uniform epsilon formulation for arbitrarily large joint samples. -/
theorem block_square_small {ε : ℝ} (pe : 0 < ε) :
    ∃ u₀ : ℕ, ∀ u n M : ℕ, u₀ ≤ u → Sampling (index u) n M →
      ∀ t (g : Recipe M t) (Y : Heights M t),
        ((plan g Y).ks.length:ℝ) * (step M)^2 < ε := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((60/ε)^6)
  refine ⟨threshold+q,?_⟩
  intro u n M hu S t g Y
  have h : threshold ≤ u := by omega
  have v : (q:ℝ) ≤ index u := by exact_mod_cast (show q ≤ index u by unfold index;omega)
  have r := hq.trans_le (v.trans (TailTest.index_le S))
  have p : 0 < T M := by linarith only [large h S]
  have k : 60 / ε < (T M)^((1:ℝ)/6) := by
    by_contra! a
    have w := pow_le_pow_left₀ (by positivity) a 6
    rw [← rpow_mul_natCast p.le,show (1:ℝ)/6 * ↑(6:ℕ) = 1 by norm_num,rpow_one] at w
    exact (not_lt_of_ge w) r
  apply (block_square h S g Y).trans_lt
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ pe).mp k

end OPAC038.Shift
