import SliceCalibration
import ShiftAverage

/-!
The calibrated first-order error for all later blocks of a single
fitted plan. The height at level one includes the binary adjustment.
The same inequality also covers the remaining rounded heights.
-/
noncomputable section
open Real Finset
namespace OPAC038.Tilt.Sweep.ScaleSum
open Singletons
variable {d n M : ℕ}

theorem error_rate (S : Sampling d n M) :
    errorBound d M * 2^d ≤ 2*(scale d:ℝ) := by
  have h := S.big
  have p : 0 < (scale d:ℝ) := by unfold scale;positivity
  have a : 0 < Saddle.alpha := by linarith only [Saddle.alpha_bounds.1]
  have low : (scale d:ℝ) ≤ Saddle.alpha * ((M:ℝ)+Saddle.alpha * scale d) := by
    have q := mul_le_mul_of_nonneg_right Saddle.alpha_bounds.1 p.le
    have k := mul_le_mul_of_nonneg_right Saddle.alpha_bounds.1
      (by positivity : 0 ≤ (M:ℝ)+Saddle.alpha * scale d)
    linarith only [q,k,Nat.cast_nonneg (α:=ℝ) M]
  have v := Moments.small_power_error h (m:=0) (by decide)
  norm_num at v
  have t : (5:ℝ)*2^d ≤ scale d := by
    have z : 5 * 2^d ≤ scale d := by
      apply (Nat.mul_le_mul_right (2^d) (by decide : 5 ≤ 2^3)).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast z
  have upper : (M:ℝ) ≤ 4*(scale d:ℝ) := by exact_mod_cast S.scaleUpper
  rw [errorBound,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 2*(scale d:ℝ)))
  linarith only [v,mul_le_mul_of_nonneg_right t p.le,
    mul_le_mul_of_nonneg_right upper (by positivity : (0:ℝ) ≤ 2^d)]

end OPAC038.Tilt.Sweep.ScaleSum

namespace OPAC038.Tilt.Saddle
open Sweep Sweep.ScaleSum Growth Singletons
variable {u n M R b l L H : ℕ} {t : List ℕ} {f : ℕ → ℕ}

/-- Residual of the continuous linear saddle equation evaluated at a
fitted integer height using the actual sampling scale. -/
def residual (d M L l R b H : ℕ) : ℝ :=
  (scale d:ℝ) * (log (1+(b:ℝ)/R)/b) - R - delta M L l * H

def allowance (d M L l R : ℕ) : ℝ :=
  errorBound d M / R + delta M L l * ((startBlock M:ℝ)+1/2)

theorem height_residual {d : ℕ} (S : Sampling d n M) (hf : Profile n f)
    (e : Estimates d f) (st : ValidStep M R b) (p : 1 ≤ l) (le : l ≤ L)
    (adj : height M L l R b ≤ H ∧ H ≤ height M L l R b + startBlock M) :
    |residual d M L l R b H| ≤ allowance d M L l R := by
  have r : (0:ℝ) < R := by exact_mod_cast (show 0 < R by have := st.wide;omega)
  have pb : (0:ℝ) < b := by exact_mod_cast st.positive
  have a : 0 < alpha := by linarith only [alpha_bounds.1]
  have z : 0 < delta M L l := radius_pos (by have := st.before;omega) p
  have w := (rounded st p le).2
  have hq : |(H:ℝ) - rawHeight M L l R b| ≤ (startBlock M:ℝ)+1/2 := by
    have x : (height M L l R b:ℝ) ≤ H := by exact_mod_cast adj.1
    have y : (H:ℝ) ≤ (height M L l R b:ℝ) + startBlock M := by exact_mod_cast adj.2
    exact abs_le.mpr ⟨by linarith [(abs_le.mp w).1,Nat.cast_nonneg (α:=ℝ) (startBlock M)],
      by linarith [(abs_le.mp w).2]⟩
  let q := log (1+(b:ℝ)/R)/b
  have nn : 0 ≤ q := div_nonneg (log_nonneg (by linarith [div_pos pb r])) pb.le
  have cap : q ≤ 1/(R:ℝ) := by
    unfold q
    rw [div_le_iff₀ pb,one_div,inv_mul_eq_div]
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+(b:ℝ)/R)]
  have c : (M:ℝ)/alpha * q - R = delta M L l * rawHeight M L l R b := by
    apply mul_right_cancel₀ r.ne'
    have i := saddle_identity st p L
    have eq : (M:ℝ)*(log (1+(b:ℝ)/R)/(alpha*((b:ℝ)/R))) = M/alpha*q*R := by
      unfold q;field_simp;ring
    rw [eq] at i
    linarith only [i]
  have eq : residual d M L l R b H =
      ((scale d:ℝ) - M/alpha) * q - delta M L l * ((H:ℝ)-rawHeight M L l R b) := by
    change (scale d:ℝ)*q - R - _ = _
    linarith only [c]
  rw [eq,allowance]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg nn,abs_of_pos z]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hq z.le)
  rw [← mul_one_div (errorBound d M) (R:ℝ)]
  exact mul_le_mul (fitted_calibration S hf e).le cap nn
    ((abs_nonneg _).trans (fitted_calibration S hf e).le)

/-- Walk every later block with its actual earlier count. -/
def calibratedList (d M L : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | l, R, (b,H)::xs => ValidStep M R b ∧
      |residual d M L l R b H| ≤ allowance d M L l R ∧
      calibratedList d M L (l+1) (R+b) xs

theorem calibrated_tail (h : threshold ≤ u) (S : Sampling (index u) n M)
    (hf : Profile n f) (e : Estimates (index u) f)
    (wide : 400 ≤ R) (lo : 1 ≤ l) (top : l+t.length ≤ L+1) (g : Tail M R t) :
    calibratedList (index u) M L l R (heights M L l R t) := by
  induction t generalizing R l with
  | nil => trivial
  | cons b t ih =>
    cases g with
    | more _ _ before next =>
      rw [List.length_cons] at top
      have v := step_small (initial h) S
      have st := following v.1 v.2 wide before
      rw [heights,calibratedList]
      exact ⟨st,height_residual S hf e st lo (by omega) ⟨le_rfl,Nat.le_add_right _ _⟩,
        ih (by omega) (by omega) (by omega) next⟩

theorem calibrated_row {x y : ℕ} (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) (fit : Layout.Built n (plan g (analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Estimates (index u) f) :
    let P := plan g (analyticHeights h S g)
    calibratedList (index u) M (t.length+1) 1 (startBlock M) ((P.b,y)::P.rest) := by
  intro P
  have a := fit.adjustment
  have v := initial_step h S
  rw [calibratedList]
  exact ⟨v,height_residual S hf e v le_rfl (by omega) ⟨a.1,a.2.le⟩,
    calibrated_tail h S hf e (by have := v.wide;change 400 ≤ startBlock M + second M;omega)
      (by decide : 1 ≤ 2) (by omega) g.follows⟩

end OPAC038.Tilt.Saddle
