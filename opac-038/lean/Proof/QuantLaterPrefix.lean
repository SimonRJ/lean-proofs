import QuantGap
import SliceFitted

/-! Prefix error adapted to each later depth. The scale sqrt(2^d)
dominates every fixed power of log M. The estimates allow arbitrary
prefix lengths, including beyond the support of the profile. -/
noncomputable section
open Finset Real
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Moments WindowLaw
namespace IdealAbel
variable {a : Sample} {f : ℕ → ℕ}

def X (a : Sample) := (2:ℝ)^(index a.u)
def Y (a : Sample) := √(X a)

theorem X_one (a : Sample) : 1 ≤ X a := one_le_pow₀ (by norm_num)
theorem Y_one (a : Sample) : 1 ≤ Y a := by
  simpa [Y] using Real.sqrt_le_sqrt (X_one a)
theorem X_pos (a : Sample) : 0 < X a := zero_lt_one.trans_le (X_one a)
theorem Y_pos (a : Sample) : 0 < Y a := zero_lt_one.trans_le (Y_one a)
theorem Y_le (a : Sample) : Y a ≤ X a := by
  have := X_one a
  rw [Y,Real.sqrt_le_iff]
  exact ⟨(X_pos a).le, by nlinarith⟩

theorem scale_facts (a : Sample) :
    (X a)^3 ≤ (a.M:ℝ) ∧ (a.M:ℝ) ≤ (X a)^10 := by
  have ih := a.S.toSampling.big
  obtain ⟨h,y⟩ := size_bracket a.S.toSampling
  unfold X
  rw [← pow_mul,← pow_mul]
  constructor
  · exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : index a.u * 3 ≤ 8*index a.u-3)).trans h
  · exact_mod_cast y.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 8*index a.u+2 ≤ index a.u * 10))

theorem ratio_facts (a : Sample) (i : Fin a.tail.length) :
    laterDepth a i * X a ^ 2 ≤ 1 ∧ Y a ≤ (a.M:ℝ)*laterDepth a i ∧
    laterDepth a i * Y a ≤ 1 := by
  have hm : 1 ≤ (a.M:ℝ) := by
    exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling; omega)
  have mp := zero_lt_one.trans_le hm
  have h : X a ^ 2 ≤ (a.M:ℝ)^((1:ℝ)/3) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast mp.le,show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,
      Real.rpow_one,← pow_mul,X,← pow_mul]
    have ih := a.S.toSampling.big
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : index a.u * (2*3) ≤ 8*index a.u-3)).trans (size_bracket a.S.toSampling).1
  have le : Y a ≤ X a ^ 2 := (Y_le a).trans (le_self_pow₀ (X_one a) (by decide : 2 ≠ 0))
  have u : laterDepth a i * X a ^ 2 ≤ 1 := by
    have p := mul_le_mul (laterDepth_scale a i).2 h (sq_nonneg _) (by positivity)
    exact p.trans_eq (inv_mul_cancel₀ (by positivity))
  refine ⟨u,le.trans (h.trans ?_), (mul_le_mul_of_nonneg_left le (later_pos a i).le).trans u⟩
  have lo := (Saddle.radii (L:=a.tail.length) (l:=i.val+1) hm (by omega) i.isLt).1
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lo mp.le)
  rw [show (1:ℝ)/3 = -(2:ℝ)/3+1 by norm_num,Real.rpow_add mp,Real.rpow_one,mul_comm]

theorem rate {B : ℝ} (hB : 0 < B) (d : ℕ) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → B*Saddle.T a.M^d ≤ Y a := by
  obtain ⟨m,hm⟩ := gap_poly (show 0 < B^20 by positivity) (d*20)
  refine ⟨m,?_⟩
  intro a am
  apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (Y_pos a).le
  rw [mul_pow,← pow_mul,show 20 = 2*10 by decide, pow_mul (Y a),Y,
    Real.sq_sqrt (X_pos a).le]
  exact ((hm a am).trans (gap_third a)).trans
    ((Real.rpow_le_self_of_one_le (by exact_mod_cast
      (show 1 ≤ a.M by have := big_M a.S.toSampling; omega)) (by norm_num)).trans (scale_facts a).2)

theorem unbounded_prefix (a : Sample) (hf : Profile a.n f)
    (reg : Sweep.Regular (index a.u) a.M f) (j : ℕ) :
    |(OPAC038.weight j f : ℝ) - j*(scale (index a.u):ℝ)| ≤
      (scale (index a.u):ℝ)*√(j:ℝ)*factor (index a.u) + (j:ℝ)^2 := by
  have nn : 0 ≤ factor (index a.u) := by unfold factor; positivity
  by_cases hz : j = 0
  · simp [hz,OPAC038.weight,OPAC038.total]
  by_cases h : j ≤ Tilt.width (index a.u)
  · exact reg.estimates.abel _ (by omega) h
  have l : a.n ≤ Tilt.width (index a.u) := a.S.toSampling.banded.2
  have b : a.n ≤ j := l.trans (le_of_not_ge h)
  have w : OPAC038.weight j f = a.n := by
    rw [← hf.2.2]
    unfold OPAC038.weight
    exact Divisor.extend _ b (by intro k hk; rw [hf.2.1 k hk,mul_zero])
  have u : (scale (index a.u):ℝ) ≤ j := by
    have p : 0 < scale (index a.u) := by unfold scale; positivity
    exact_mod_cast le_trans (by unfold Tilt.width; nlinarith : scale (index a.u) ≤ Tilt.width (index a.u))
      (le_of_not_ge h)
  have v : (OPAC038.weight j f:ℝ) ≤ j := by rw [w];exact_mod_cast b
  have jp : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have r : |(OPAC038.weight j f : ℝ) - j*(scale (index a.u):ℝ)| ≤ (j:ℝ)^2 := by
    rw [abs_le]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) j),
        Nat.cast_nonneg (α:=ℝ) (OPAC038.weight j f)]
    · nlinarith only [v,jp,show 0 ≤ (j:ℝ)*scale (index a.u) by positivity]
  exact r.trans (le_add_of_nonneg_left (by positivity))

theorem calibration (a : Sample) (hf : Profile a.n f)
    (reg : Sweep.Regular (index a.u) a.M f) :
    Y a * |(scale (index a.u):ℝ) - a.M/Saddle.alpha| ≤ 10*(a.M:ℝ) := by
  have t := (ScaleSum.fitted_calibration a.S.toSampling hf reg.estimates).le
  have q := mul_le_mul (Y_le a) t (abs_nonneg _) (X_pos a).le
  rw [mul_comm (X a)] at q
  refine (q.trans (ScaleSum.error_rate a.S.toSampling)).trans ?_
  exact_mod_cast (show 2*scale (index a.u) ≤ 10*a.M by have := a.S.toSampling.scaleLower; omega)

theorem normalized_prefix (a : Sample) (hf : Profile a.n f)
    (reg : Sweep.Regular (index a.u) a.M f) (i : Fin a.tail.length) (j : ℕ) :
    let d := laterDepth a i
    d * Y a * |(OPAC038.weight j f:ℝ) - (j:ℝ)*(a.M/Saddle.alpha)| ≤
      20*(a.M:ℝ)*(1+d*j)^2 := by
  let d := laterDepth a i
  let L := (scale (index a.u):ℝ)
  let F := factor (index a.u)
  have Lb : L ≤ 5*(a.M:ℝ) := by unfold L; exact_mod_cast a.S.toSampling.scaleLower
  have Ln : 0 ≤ L := by unfold L; positivity
  have fn : 0 ≤ F := by unfold F factor; positivity
  have fp : F^2 ≤ X a := by
    have t : (82+48*(index a.u:ℝ))^2 ≤ X a := by
      unfold X; exact_mod_cast factor_square a.S.toSampling.big
    refine le_trans (pow_le_pow_left₀ fn ?_ 2) t
    unfold F factor;linarith
  obtain ⟨h1,h2,_⟩ := ratio_facts a i
  have dp : 0 < d := later_pos a i
  have yp := Y_pos a
  have sb : d*Y a*√(j:ℝ)*F ≤ 1+d*j := by
    apply le_of_sq_le_sq _ (by positivity)
    have t : d * X a * F^2 ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left fp (mul_pos dp (X_pos a)).le) ?_
      rw [mul_assoc,← sq]; exact h1
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Y,Real.sq_sqrt (X_pos a).le]
    linarith only [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ d*(j:ℝ)),
      show 0 ≤ d*(j:ℝ) by positivity, sq_nonneg (d*(j:ℝ))]
  have b1 : d*Y a*(L*√(j:ℝ)*F) ≤ 5*(a.M:ℝ)*(1+d*j) := by
    linarith only [mul_le_mul Lb sb (by positivity) (by positivity)]
  have b2 : d*Y a*(j:ℝ)^2 ≤ (a.M:ℝ)*(d*j)^2 := by
    linarith only [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ d*(j:ℝ)^2)]
  have b3 : d*Y a*(j*|L-a.M/Saddle.alpha|) ≤ 10*(a.M:ℝ)*(d*j) := by
    linarith only [mul_le_mul_of_nonneg_right (calibration a hf reg) (by positivity : 0 ≤ d*j)]
  have bb : |(OPAC038.weight j f:ℝ) - (j:ℝ)*(a.M/Saddle.alpha)| ≤
       L*√(j:ℝ)*F + (j:ℝ)^2 + j*|L-a.M/Saddle.alpha| := by
    rw [show (OPAC038.weight j f:ℝ) - (j:ℝ)*(a.M/Saddle.alpha) =
        ((OPAC038.weight j f:ℝ)-j*L) + j*(L-a.M/Saddle.alpha) by ring]
    refine (abs_add_le _ _).trans (add_le_add (unbounded_prefix a hf reg j) ?_)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left bb (show 0 ≤ d*Y a by positivity)).trans ?_
  linarith only [b1,b2,b3, Nat.cast_nonneg (α:=ℝ) a.M,
    show 0 ≤ (a.M:ℝ)*(d*j) by positivity, show 0 ≤ (a.M:ℝ)*(d*j)^2 by positivity]

end IdealAbel
end OPAC038.Torus.Iterated.Fitted.Outside

