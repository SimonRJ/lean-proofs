import QuantPairBase

/- Keep the cubic coefficient of the principal pair logarithm. The next
order remainder is O(step), uniformly on the full spatial disk. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference

theorem rate_pair_taylor_scalar {t : ℂ} (ht : ‖t‖ ≤ 1/2) :
    ‖Complex.log (1 - Complex.I*t) - (-Complex.I*t+t^2/2 + Complex.I*t^3/3)‖ ≤ ‖t‖^4 := by
  have eq : Complex.logTaylor (3+1) (-Complex.I*t) = -Complex.I*t + t^2/2 + Complex.I*t^3/3 := by
    conv_lhs => rw [Complex.logTaylor_succ,show (3:ℕ) = 2+1 from rfl,Complex.logTaylor_succ,show (2:ℕ) = 1+1 from rfl,Complex.logTaylor_succ,
        show (1:ℕ) = 0+1 from rfl,Complex.logTaylor_succ,Complex.logTaylor_zero]
    norm_num
    ring_nf
    have i3 : Complex.I^3 = -Complex.I := by rw [pow_succ,Complex.I_sq]; ring
    rw [Complex.I_sq,i3]
    ring
  have l : ‖-Complex.I*t‖ = ‖t‖ := by rw [norm_mul,norm_neg,Complex.norm_I,one_mul]
  have h := Complex.norm_log_sub_logTaylor_le 3 (show ‖-Complex.I*t‖ < 1 by linarith)
  rw [l,eq,neg_mul,← sub_eq_add_neg] at h
  have t2 : (1-‖t‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
    linarith
  norm_num at h
  rw [neg_mul]
  linarith only [h,mul_le_mul_of_nonneg_left t2 (pow_nonneg (norm_nonneg t) 4),
    pow_nonneg (norm_nonneg t) 4]

def pairCubic (a : Sample) (i : Fin a.tail.length) : ℂ :=
  (laterBefore a i:ℂ) / (laterDim a i:ℂ) *
    (Complex.I * (laterSigma a widthJ i:ℂ)^3 / 3)

theorem pairCubic_norm (a : Sample) (i : Fin a.tail.length) :
    ‖pairCubic a i‖^2 ≤ 500000*step a.M := by
  let σ := laterSigma a widthJ i
  have ps : 0 < σ := (laterSigma_step a i).1
  have c : ‖pairCubic a i‖ ≤ 100*σ := by
    simp only [pairCubic,norm_mul,norm_div,norm_pow,Complex.norm_I,Complex.norm_natCast,
      Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,abs_of_pos (laterSigma_step a i).1]
    unfold σ at *
    linarith only [ps,mul_le_mul_of_nonneg_right (pair_scale_sq a i) ps.le]
  refine (pow_le_pow_left₀ (norm_nonneg _) c 2).trans ?_
  unfold σ
  linarith only [(laterSigma_step a i).2]

theorem fitted_pair_taylor_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ (i : Fin a.tail.length) (z : ℂ), ‖z‖ ≤ 40*R →
      ‖fittedPairMain a i.succ z - pairQuadratic a i z - pairCubic a i*z^3‖ ≤
        5000*(40*R)^4*step a.M := by
  have rp : 0 < 40*R := by linarith
  obtain ⟨m,hm⟩ := laterSigma_small (show 0 < (1/2)/(40*R) by positivity)
  refine ⟨m,?_⟩
  intro a ha i z hz
  let σ := laterSigma a widthJ i
  have ps : 0 < σ := (laterSigma_step a i).1
  have c : σ * (40*R) ≤ 1/2 := ((lt_div_iff₀ rp).mp (hm a ha i)).le
  let t := (σ:ℂ)*z
  have ht : ‖t‖ ≤ σ*(40*R) := by
    unfold t
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ps]
    exact mul_le_mul_of_nonneg_left hz ps.le
  have e : fittedPairMain a i.succ z - pairQuadratic a i z - pairCubic a i*z^3 =
      (laterBefore a i:ℂ) / (laterDim a i:ℂ) *
      (Complex.log (1 - Complex.I*t) - (-Complex.I*t+t^2/2+Complex.I*t^3/3)) := by
    rw [fittedPairMain_later,mul_assoc Complex.I,pairQuadratic,pairCubic]
    dsimp only [t,σ]
    ring
  rw [e,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((rate_pair_taylor_scalar (ht.trans c)).trans
    (pow_le_pow_left₀ (norm_nonneg _) ht 4)) (by positivity :
      0 ≤ (laterBefore a i:ℝ)/laterDim a i)).trans ?_
  have w := mul_le_mul (pair_scale_sq a i) (laterSigma_step a i).2 (by positivity) (by norm_num)
  unfold σ
  linarith only [mul_le_mul_of_nonneg_right w (pow_nonneg rp.le 4)]

#print axioms rate_pair_taylor_scalar
#print axioms pairCubic_norm
#print axioms fitted_pair_taylor_rate
end OPAC038.Torus.Iterated.Fitted.Outside
