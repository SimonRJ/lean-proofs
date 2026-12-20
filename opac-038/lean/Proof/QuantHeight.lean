import FittedPowers

/-!
# The first height of a fitted row and its degree correction

The adjusted second block enters through the bound Shift.row_tail.
The denominator in the unrounded saddle height contains the full
first multiplicity. Its cancellation against the rank scale gives
a strict power saving in M before any frequency is chosen.
-/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Layout WindowLaw

theorem fitted_height_top (a : Sample) (f : ℕ → ℕ) :
    (fittedSource a f).height (first a) = a.x := by
  have np : 0 < 2^a.fittedPlan.k := by positivity
  change a.row[0]?.getD 0 = a.x
  rw [Sample.row, Plan.row, Fit.shape,List.append_assoc,
    List.getElem?_append_left (by simpa only [List.length_replicate] using np),
    List.getElem?_replicate,if_pos np]
  rfl

theorem fitted_height_tail (a : Sample) :
    |(a.n:ℝ) - (N a:ℝ)*a.x| ≤ 5*(a.M:ℝ)^((5:ℝ)/3)*(Saddle.T a.M)^5 := by
  let L := a.L.length+1
  let H := Saddle.rawHeight a.M L 1 (Saddle.startBlock a.M) (second a.M)
  let T := Saddle.T a.M
  have m : 1 ≤ (a.M:ℝ) := by
    exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling;omega)
  have mp : 0 < (a.M:ℝ) := by linarith only [m]
  have t1 : 1 ≤ T := by unfold T; linarith only [a.large]
  have tp : 0 < T := by linarith only [t1]
  have pl : 1 ≤ L := Nat.succ_pos _
  have st := Saddle.initial_step a.h a.S.toSampling
  have hp : 0 ≤ H := le_trans (by norm_num) (Saddle.raw_large st le_rfl pl)
  have raw : H * (Saddle.delta a.M L 1 * Saddle.startBlock a.M) ≤ (a.M:ℝ) :=
    (Saddle.raw_bounds st le_rfl L).2
  have dn := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Saddle.radii m le_rfl pl).1
    (Nat.cast_nonneg (α:=ℝ) (Saddle.startBlock a.M))) hp
  have hn : H * Saddle.startBlock a.M ≤ (a.M:ℝ)^((5:ℝ)/3) := by
    have w := dn.trans raw
    rw [show (-(2:ℝ)/3) = -(2/3) by ring,Real.rpow_neg mp.le,
      mul_left_comm,← div_eq_inv_mul,div_le_iff₀ (by positivity)] at w
    rw [show (5:ℝ)/3 = 2/3+1 by ring,Real.rpow_add_one mp.ne',mul_comm _ (a.M:ℝ)]
    exact w
  have hroot : H * √(a.M:ℝ) ≤ 2 * (a.M:ℝ)^((5:ℝ)/3) * T^5 := by
    refine (mul_le_mul_of_nonneg_left (Saddle.first_room a.h a.S.toSampling).2.2 hp).trans ?_
    change H * (Saddle.startBlock a.M * (2*T^5)) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hn (pow_nonneg tp.le 5)]
  have sm : √(a.M:ℝ) ≤ (a.M:ℝ) := by
    rw [sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le m (by norm_num : (1:ℝ)/2 ≤ 1)).trans (rpow_one _).le
  have mt : (a.M:ℝ) ≤ (a.M:ℝ)^((5:ℝ)/3) * T^5 := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ t1 (n:=5)))
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le m (by norm_num))
  obtain ⟨low,high⟩ := Shift.row_tail a.fit
  change 0 ≤ (a.n:ℝ) - (N a:ℝ)*a.x at low
  change (a.n:ℝ) - (N a:ℝ)*a.x ≤
    (Saddle.height a.M L 1 (Saddle.startBlock a.M) (second a.M):ℝ)*√(a.M:ℝ) + a.M + 1 at high
  have round := (abs_le.mp (Saddle.rounded st le_rfl pl).2).2
  change (Saddle.height a.M L 1 (Saddle.startBlock a.M) (second a.M):ℝ)-H ≤ 1/2 at round
  rw [abs_of_nonneg low]
  change _ ≤ 5*(a.M:ℝ)^((5:ℝ)/3)*T^5
  linarith only [high,hroot,m,sm,mt,mul_le_mul_of_nonneg_right round (Real.sqrt_nonneg (a.M:ℝ))]

#print axioms fitted_height_top
#print axioms fitted_height_tail
end OPAC038.Torus.Iterated.Fitted.Outside

