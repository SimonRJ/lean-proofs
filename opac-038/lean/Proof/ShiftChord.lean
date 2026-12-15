import ShiftScale

/-!
# Chords of displaced nodes

Angles are measured in turns. The second estimate uses the shortest
representative modulo one so that the pair cost can be applied globally.
-/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Tilt Tilt.Sweep Outlier Clipped
variable {N n M t : ℕ} {H : ℝ}

theorem chord_exp (z : ℂ) (h : |z.re| ≤ 1/2) :
    ‖1-Complex.exp z‖ ≤ 4*‖z‖ := by
  rcases le_total ‖z‖ 1 with a|a
  · rw [norm_sub_rev]
    linarith only [Complex.norm_exp_sub_one_le a,norm_nonneg z]
  · apply (norm_sub_le _ _).trans
    rw [norm_one, Complex.norm_exp]
    have e := exp_two h
    rw [sub_zero,abs_of_pos (exp_pos _)] at e
    linarith only [a,e]

theorem diff_limit (R : ℝ) (p : 0 ≤ R) (s : Fin N → ℝ)
    (hs : ∀ i, |s i| ≤ 2*π*R/1000000) (i j : Fin N) : |s i - s j| ≤ R := by
  apply (abs_sub _ _).trans
  linarith only [hs i,hs j,p,mul_le_mul_of_nonneg_right Real.pi_le_four p]

theorem chord_limit {R s a : ℝ} (x : ℝ) (r : R ≤ 1/16)
    (hs : |s| ≤ R) (ha : |a| ≤ R) :
    ‖1-Complex.exp ((s:ℂ) + Complex.ofReal (2*π*x+a)*Complex.I)‖ ≤
      64*(|x| + R) := by
  apply (chord_exp _ (by simp;linarith only [hs,r])).trans
  have e := norm_add_le (s:ℂ) (Complex.ofReal (2*π*x+a)*Complex.I)
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs] at e
  have b := abs_add_le (2*π*x) a
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*π)] at b
  linarith only [e,b,hs,ha,abs_nonneg x,abs_nonneg a,
    mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg x)]

theorem node_ratio (X s a : Fin N → ℝ) (i j : Fin N) :
    node X s a i / node X s a j =
      Complex.exp (Complex.ofReal (s i-s j) +
        Complex.ofReal (2*π*(X i-X j)+(a i-a j))*Complex.I) := by
  rw [node,node,← Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem node_pair (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (pos : 0 < H) (size : H ≤ Saddle.T M) (X s a : Fin N → ℝ)
    (hs : ∀ i, |s i| ≤ 2*π*radius M H/1000000)
    (ha : ∀ i, |a i| ≤ 2*π*radius M H/1000000) (i j : Fin N) :
    ‖1 - node X s a i / node X s a j‖ ≤ 64*(|X i - X j| + radius M H) := by
  have c := top_cut h S pos size
  rw [node_ratio]
  exact chord_limit _ c.small (diff_limit _ c.pos.le _ hs i j) (diff_limit _ c.pos.le _ ha i j)

theorem chord_wrap (s x a : ℝ) :
    Complex.exp ((s:ℂ) + Complex.ofReal (2*π*rel (x:UnitAddCircle)+a)*Complex.I) =
      Complex.exp ((s:ℂ) + Complex.ofReal (2*π*x+a)*Complex.I) := by
  have c := cast_rel (x:UnitAddCircle)
  obtain ⟨m,z⟩ := close_iff.mpr (show dist (rel (x:UnitAddCircle):UnitAddCircle)
    (x:UnitAddCircle) ≤ 0 by rw [c,dist_self])
  have w := sub_eq_zero.mp (abs_nonpos_iff.mp z)
  rw [w,show (s:ℂ) + Complex.ofReal (2*π*(x+m)+a)*Complex.I =
    ((s:ℂ) + Complex.ofReal (2*π*x+a)*Complex.I) + m*(2*π*Complex.I) by
      push_cast;ring,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem node_pair_wrap (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (pos : 0 < H) (size : H ≤ Saddle.T M) (X s a : Fin N → ℝ)
    (hs : ∀ i, |s i| ≤ 2*π*radius M H/1000000)
    (ha : ∀ i, |a i| ≤ 2*π*radius M H/1000000) (i j : Fin N) :
    ‖1 - node X s a i / node X s a j‖ ≤
      64*(|rel ((X i-X j:ℝ):UnitAddCircle)| + radius M H) := by
  have c := top_cut h S pos size
  rw [node_ratio,← chord_wrap]
  exact chord_limit _ c.small (diff_limit _ c.pos.le _ hs i j) (diff_limit _ c.pos.le _ ha i j)

end OPAC038.Shift

