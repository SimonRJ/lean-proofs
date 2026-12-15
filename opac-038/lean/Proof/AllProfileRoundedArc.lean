import AllProfileRounded
import AllProfileRoundedWindow
import AllProfileRadius

/-! The fixed precision needed for the original pair obligation,
now at every nearest-square cutoff. -/
noncomputable section
open Filter Real Finset Topology
namespace OPAC038.Tilt.ExactDegree.Rounded
open Sweep Obstruction Arc Comparison
variable {n M r : ℕ} {f : ℕ → ℕ} {S : ℕ → ℂ} {t b : ℝ}

theorem log_floor : ∀ᶠ n in atTop, ∀ M, Nearest n M → ∀ f, rejected n f = false →
    ∀ t : ℝ, Window M t → ∀ z : Arc.C,
      99/100 * Kernel.gain z (exp (-t)) * lengthScale n ≤
        chargeSum z (exp (-t)) f (standard M) := by
  filter_upwards [facts,tests_budget,rounded_event (arc_conditions 5000 (2*(64007+4*4200))),
    eventually_gt_atTop (0:ℕ)] with n h j a hn
  intro M near f ok t win z
  have y := h M near
  have cond := a M near
  dsimp only at cond
  rw [square_root,square_cut] at cond
  obtain ⟨_,mh,hk,_,_,co,g⟩ := cond
  obtain ⟨pos,lt,cut,far⟩ := g t win.1 win.2
  have u := j.trans (show (64007+4*4200)*log (n:ℝ) ≤
      2*(64007+4*4200)*log ((M^2:ℕ):ℝ) by linarith only [y.growth])
  have cost := (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 16*((5000:ℕ):ℝ)^2)).trans co
  have v := AllMoment.sharp z (length_positive hn) (by decide : 100 ≤ 5000) mh hk y.cut
    y.order pos lt cut far cost (arc_pass (mh.trans (hk.trans y.cut)) f ok)
  rw [show 1-50/((5000:ℕ):ℝ)=99/100 by norm_num] at v
  exact v

theorem pay_log (h : Facts n M) (v : Window M t) (sep : 999*t ≤ 1000*b)
    (hr : 0 < r) (rank : 200*r^2 ≤ 129*M)
    (ref : reference S (standard M) r) (z : Arc.C)
    (floor : 99/100 * Kernel.gain z (exp (-t)) * lengthScale n ≤
      chargeSum z (exp (-t)) f (standard M)) :
    102/100 * weylLog z (exp (-b)) ≤ deficit z (exp (-t)) f S (standard M) := by
  obtain ⟨p,small,_⟩ := window_bounds h.one h.large v
  have l : exp (-b) < 1 := exp_lt_one_iff.mpr (by linarith only [p,sep])
  have a := mul_le_mul_of_nonneg_right (gain_ratio (by norm_num : (0:ℝ) < 1/1000)
    (by norm_num) p small (by linarith only [sep] : (1-1/1000)*t ≤ b) z)
    (Nat.cast_nonneg (α:=ℝ) (lengthScale n))
  have m : 200*(r:ℝ)^2 ≤ 129*M := by exact_mod_cast rank
  have c : 102/100 * ceiling r^2 ≤ 99/100 * (1-3*(1/1000)) * lengthScale n := by
    unfold ceiling
    linarith only [m,h.cal,h.one]
  have w := mul_le_mul_of_nonneg_left c (gain_nonneg z (exp_pos (-b)).le)
  rw [← weyl_eq z (exp_pos (-b)).le l] at a w
  apply le_of_mul_le_mul_right _ (by unfold ceiling; positivity : 0 < 2*ceiling r^2)
  apply le_trans _ (le_trans floor ?_)
  · linarith only [a,w]
  rw [deficit,Finset.sum_mul]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨A,B⟩ := ref (i+1) (by omega) (mem_range.mp hi)
  exact term_le z (exp_pos (-t)).le A B

#print axioms log_floor
#print axioms pay_log
end OPAC038.Tilt.ExactDegree.Rounded

