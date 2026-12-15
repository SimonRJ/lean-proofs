import QuantRateExteriorGroup

/- Quantitative Lipschitz bounds for the angular terms. Both radial
arguments are allowed to change, with a common positive lower bound. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside.Quiet
open Tilt Tilt.Sweep Arc Chord Comparison

variable {d r s η : ℝ}

private theorem exp_one_side (hr : d ≤ r) (s : ℝ) :
    exp (-r) - exp (-s) ≤ exp (-d)*|r-s| := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (r-s)) (exp_pos (-r)).le
  rw [←exp_add,show -r+(r-s) = -s by ring] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (neg_le_neg hr)) (abs_nonneg (r-s)))
  linarith only [h,mul_le_mul_of_nonneg_left (neg_le_abs (r-s)) (exp_pos (-r)).le]

theorem exp_change (hr : d ≤ r) (hs : d ≤ s) :
    |exp (-r) - exp (-s)| ≤ exp (-d)*|r-s| := by
  have h := exp_one_side hs r
  rw [abs_sub_comm s r] at h
  exact abs_sub_le_iff.mpr ⟨exp_one_side hr s,h⟩

private theorem log_one_side (hd : 0 < d) (hr : d ≤ r) (hs : d ≤ s) :
    (log r - log s)*d ≤ |r-s| := by
  have sp := hd.trans_le hs
  have u := Real.log_le_sub_one_of_pos (div_pos (hd.trans_le hr) sp)
  rw [log_div (hd.trans_le hr).ne' sp.ne',div_sub_one sp.ne',le_div_iff₀ sp] at u
  by_cases h : 0 ≤ log r - log s
  · exact (mul_le_mul_of_nonneg_left hs h).trans (u.trans (le_abs_self _))
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hd.le).trans (abs_nonneg _)

theorem log_change (hd : 0 < d) (hr : d ≤ r) (hs : d ≤ s) :
    |log r - log s| * d ≤ |r-s| := by
  have h := log_one_side hd hs hr
  rw [abs_sub_comm s r] at h
  rw [← abs_of_pos hd,← abs_mul,abs_le]
  constructor <;> linarith only [h,log_one_side hd hr hs]

theorem radial_lower (hd : 0 < d) (hd' : d ≤ 1) (hr : d/4 ≤ r) :
    d/8 ≤ 1-exp (-r) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (d/4))
      (by linarith : 0 ≤ 1-d/8)
  have b : exp (-(d/4)) ≤ 1-d/8 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    nlinarith only [hd,hd',h]
  linarith only [b,exp_le_exp.mpr (neg_le_neg hr)]

theorem weyl_change (hd : 0 < d) (hd' : d ≤ 1) (hr : d/4 ≤ r) (hs : d/4 ≤ s)
    (h : |r-s| ≤ η) (z w : Chord.Circle) (hz : ‖z.val-w.val‖ ≤ η) :
    |weylLog z (exp (-r)) - weylLog w (exp (-s))| * d ≤ 24*η := by
  have e := (exp_change hr hs).trans (mul_le_of_le_one_left (abs_nonneg _)
    (exp_le_one_iff.mpr (by linarith)))
  have t := radial_lower hd hd' hr
  have u := radial_lower hd hd' hs
  have den (v : Chord.Circle) (a : ℝ) : 1-exp (-a) ≤ ‖1-(exp (-a):ℂ)*v.val‖ := by
    simpa only [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos _),v.property,mul_one] using norm_sub_norm_le (1:ℂ) ((exp (-a):ℂ)*v.val)
  have p : 0 < d/8 := by positivity
  have a := log_change p t u
  rw [show 1-exp (-r)-(1-exp (-s)) = exp (-s)-exp (-r) by ring,abs_sub_comm (exp (-s))] at a
  have b := log_change p (t.trans (den z r)) (u.trans (den w s))
  have x := abs_norm_sub_norm_le (1-(exp (-r):ℂ)*z.val) (1-(exp (-s):ℂ)*w.val)
  rw [show 1-(exp (-r):ℂ)*z.val-(1-(exp (-s):ℂ)*w.val) =
      (exp (-s):ℂ)*(w.val-z.val) + ((exp (-s):ℂ)-(exp (-r):ℂ))*z.val by ring] at x
  have y := x.trans (norm_add_le _ _)
  rw [norm_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _),z.property,mul_one,
    norm_sub_rev w.val z.val,abs_sub_comm (exp (-s))] at y
  have y' := mul_le_of_le_one_left (norm_nonneg (z.val-w.val))
    (exp_le_one_iff.mpr (by linarith : -s ≤ 0))
  unfold weylLog
  rw [log_div (p.trans_le (t.trans (den z r))).ne' (p.trans_le t).ne',
    log_div (p.trans_le (u.trans (den w s))).ne' (p.trans_le u).ne',sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hd.le).trans ?_
  linarith only [a,b,y,y',h,hz,e]

theorem dist_change (z w : Chord.Circle) (k : ℕ) :
    |Kernel.dist2 z k - Kernel.dist2 w k| ≤ 2*k*‖z.val-w.val‖ := by
  have u : ‖z.val^k-w.val^k‖ ≤ (k:ℝ)*‖z.val-w.val‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,show z.val^k*z.val-w.val^k*w.val =
        z.val^k*(z.val-w.val)+(z.val^k-w.val^k)*w.val by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,norm_pow,z.property,w.property,one_pow,one_mul,mul_one,Nat.cast_succ]
      linarith only [ih]
  rw [Kernel.real_part,Kernel.real_part,
    show 2-2*(z.val^k).re-(2-2*(w.val^k).re) = -2*(z.val^k-w.val^k).re by
      rw [Complex.sub_re]; ring,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [(Complex.abs_re_le_norm _).trans u]

theorem weight_change (hr : d/4 ≤ r) (hs : d/4 ≤ s)
    (h : |r-s| ≤ η) (z w : Chord.Circle) (hz : ‖z.val-w.val‖ ≤ η) (k : ℕ) :
    |exp (-r)^k * Kernel.dist2 z k - exp (-s)^k * Kernel.dist2 w k| ≤
      6*η * (exp (-(d/4*(k:ℝ)))*k) := by
  let q := d/4*(k:ℝ)
  have hr' : q ≤ k*r := by unfold q; rw [mul_comm]; exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hs' : q ≤ k*s := by unfold q; rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs (by positivity)
  have h' := exp_change hr' hs'
  rw [← mul_sub,abs_mul (k:ℝ),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)] at h'
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,mul_neg,mul_neg]
  have e : ∀ a b c d : ℝ, a*b-c*d = (a-c)*b+c*(b-d) := by intros; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (Kernel.nonneg _ _),abs_of_pos (exp_pos _)]
  have h₁ := mul_le_mul (h'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (exp_pos _).le))
    (Kernel.upper z k) (Kernel.nonneg _ _) (by have := (abs_nonneg _).trans h; positivity)
  have h₂ := mul_le_mul (exp_le_exp.mpr (neg_le_neg hs'))
    ((dist_change z w k).trans (mul_le_mul_of_nonneg_left hz (by positivity)))
    (abs_nonneg _) (exp_pos _).le
  unfold q at *
  linarith only [h₁,h₂]

#print axioms weyl_change
#print axioms weight_change
end OPAC038.Torus.Iterated.Fitted.Outside.Quiet
