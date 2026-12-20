import AllScaleIndex
import WidthIntegral

/-! The dilogarithmic width denominator for every admissible block.
The lower margin depends on γ and survives all sufficiently large n. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}

open Torus.Iterated.Fitted.Outside (widthJ widthJ_bounds)

def ratio (R b : ℕ) := (b:ℝ)/R

def denom (n R b : ℕ) := M n / alpha * widthJ (ratio R b) - (R:ℝ)*b

def sigma (n R b : ℕ) := √((b:ℝ)^2 / denom n R b)

def tau (n L l R b : ℕ) := depth n L l * sigma n R b

theorem width_coefficient (h : Ready γ n) (u : Allowed γ n R b) :
    (γ/alpha + slack γ) * (ratio R b) ≤ widthJ (ratio R b)/alpha ∧
    widthJ (ratio R b)/alpha ≤ ratio R b := by
  let p := ratio R b
  have r : 0 < (R:ℝ) := by exact_mod_cast u.R_pos
  have bp := u.pos
  have pp : 0 < p := by unfold p ratio;positivity
  have ap : 0 < alpha := by linarith only [alpha_bounds.1]
  have ps : p ≤ 2 * v n := (div_le_iff₀ r).mpr u.small
  have a : γ + slack γ*alpha ≤ 1-p := by
    have t := mul_le_mul_of_nonneg_left alpha_bounds.2 (slack_pos h).le
    have q := h.tiny
    unfold slack at t q ⊢
    linarith only [t,q,ps,pp]
  have s : (1-p)*p ≤ p/(1+p) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [show 0 ≤ p^3 by positivity]
  obtain ⟨l,w⟩ := widthJ_bounds pp
  change (γ/alpha + slack γ)*p ≤ widthJ p / alpha ∧ widthJ p/alpha ≤ p
  rw [le_div_iff₀ ap,div_le_iff₀ ap]
  constructor
  · rw [mul_right_comm,add_mul,div_mul_cancel₀ _ ap.ne']
    exact (mul_le_mul_of_nonneg_right a pp.le).trans (s.trans l)
  · exact w.trans (le_mul_of_one_le_right pp.le alpha_bounds.1)

theorem denominator (h : Ready γ n) (u : Allowed γ n R b) :
    slack γ * (M n * ratio R b) ≤ denom n R b ∧ denom n R b ≤ M n * ratio R b := by
  have r : 0 < (R:ℝ) := by exact_mod_cast u.R_pos
  have bp := u.pos
  have pp : 0 < ratio R b := by unfold ratio;positivity
  have w := pow_le_pow_left₀ r.le u.below.le 2
  rw [goal,mul_pow,c,sq_sqrt (div_nonneg h.pos.le (by linarith only [alpha_bounds.1])),
    sq_sqrt h.mass.le] at w
  have a : (R:ℝ)^2*ratio R b = (R:ℝ)*b := by unfold ratio;field_simp;ring
  obtain ⟨lo,hi⟩ := width_coefficient h u
  rw [denom,div_mul_eq_mul_div,mul_div_assoc]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left lo h.mass.le,mul_le_mul_of_nonneg_right w pp.le,a]
  · linarith only [mul_le_mul_of_nonneg_left hi h.mass.le,
      mul_nonneg r.le (Nat.cast_nonneg (α:=ℝ) b)]

theorem sigma_bounds (h : Ready γ n) (u : Allowed γ n R b) :
    0 < denom n R b ∧ 0 < sigma n R b ∧
    (R:ℝ)*b ≤ sigma n R b ^ 2 * M n ∧
    slack γ * (sigma n R b ^ 2 * M n) ≤ (R:ℝ)*b ∧
    slack γ * sigma n R b ^ 2 ≤ 2*v n := by
  have r : 0 < (R:ℝ) := by exact_mod_cast u.R_pos
  have bp := u.pos
  have mp := h.mass
  have pp : 0 < ratio R b := by unfold ratio;positivity
  obtain ⟨lo,hi⟩ := denominator h u
  have z : 0 < denom n R b :=
    lt_of_lt_of_le (mul_pos (slack_pos h) (mul_pos mp pp)) lo
  have pos : 0 < sigma n R b := by unfold sigma;positivity
  have d : sigma n R b ^ 2 * denom n R b = (R:ℝ)*b*ratio R b := by
    rw [sigma,sq_sqrt (by positivity),div_mul_cancel₀ _ z.ne',ratio]
    field_simp;ring
  have lb : (R:ℝ)*b ≤ sigma n R b^2 * M n := by
    apply le_of_mul_le_mul_right _ pp
    linarith only [d,mul_le_mul_of_nonneg_left hi (sq_nonneg (sigma n R b))]
  have ub : slack γ * (sigma n R b^2 * M n) ≤ (R:ℝ)*b := by
    apply le_of_mul_le_mul_right _ pp
    linarith only [d,mul_le_mul_of_nonneg_left lo (sq_nonneg (sigma n R b))]
  refine ⟨z,pos,lb,ub,?_⟩
  have sq := pow_le_pow_left₀ r.le (u.rank_le h) 2
  rw [sq_sqrt mp.le] at sq
  apply le_of_mul_le_mul_right _ mp
  linarith only [ub,mul_le_mul_of_nonneg_left u.small r.le,
    mul_le_mul_of_nonneg_left sq h.step_pos.le]

theorem widths (h : Ready γ n) (p : Chain γ n (N n+B n) t) (i : Fin (B n :: t).length) :
    let L := (B n :: t).length
    let R := before n t i
    let b := dim n t i
    0 < tau n L (i.val+1) R b ∧
    slack γ * (M n * ratio R b) ≤ denom n R b ∧ denom n R b ≤ M n * ratio R b ∧
    (R:ℝ)*b ≤ sigma n R b ^ 2 * M n ∧
    slack γ * (sigma n R b ^ 2 * M n) ≤ (R:ℝ)*b ∧
    slack γ * sigma n R b ^ 2 ≤ 2*v n := by
  have u := (valid h p i).1
  obtain ⟨l,d⟩ := denominator h u
  obtain ⟨_,pos,g⟩ := sigma_bounds h u
  exact ⟨mul_pos (depth_pos h (by omega)) pos,l,d,g⟩

#print axioms widths
end OPAC038.AllScale
