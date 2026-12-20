import AllIntegralGapBand
import AllIntegralGapSplit

/-! A single cross-block inequality using the prefix slack in place of
a fixed fraction of the entire scale. The same coefficient 10⁻¹⁶
works up to the boundary after weighting the short-chord term. -/
noncomputable section
open Real Finset
namespace OPAC038.Gap
open Tilt Tilt.ExactDegree Chord Arc Comparison Sweep
variable {n K : ℕ} {S : ℕ → ℂ} {f : ℕ → ℕ} {ε d t b R s : ℝ}

set_option maxHeartbeats 1000000 in
theorem paid (hn : 0 < n) (he : 0 < ε) (hs : ε ≤ 1/100)
    (ht : 0 < t) (hts : t ≤ ε) (sep : (1-ε)*t ≤ b) (cap : b ≤ 2*d)
    (hb : b ≤ 1/2) (pr : 0 < R) (z : Arc.C)
    (ps : 0 < s) (ha : R^2 ≤ s) (c : s ≤ 2*√(n:ℝ))
    (lo : (1-10*ε)*s ≤ (1-8*ε)*(lengthScale n:ℝ))
    (hi : (1-8*ε)*(lengthScale n:ℝ) ≤ 2*s)
    (ref : TraceRange n ε S)
    (band : ∀ k : ℕ, 1 ≤ k → k ≤ lowEnd n → 1/d ≤ (k:ℝ) → (k:ℝ) ≤ 2/d →
      ‖S k‖ ≤ (1+ε)*R)
    (arc : (1-ε)*Kernel.gain z (exp (-t)) * (lengthScale n:ℝ) ≤
      Comparison.chargeSum z (exp (-t)) f (lowEnd n))
    (test : exp (-4)*angleConstant*√(n:ℝ)*(min 1 (‖z.val-1‖/d))^2 ≤
      ∑ k ∈ (Icc 1 (lowEnd n)).filter (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d),
        (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(D z.val k)^2) :
    weylLog z (exp (-b)) +
      (ε*Sweep.V z d + (s-R^2)/R^2 * Sweep.U z d)/10^16 ≤
      Sweep.deficit z (exp (-t)) f S (lowEnd n) := by
  have bp := lt_of_lt_of_le (mul_pos (by linarith : 0 < 1-ε) ht) sep
  have pd : 0 < d := by linarith
  let X := (1-8*ε)*(lengthScale n:ℝ)
  let F := chargeSum z (exp (-t)) f (lowEnd n)/(2*X)
  let W := weylLog z (exp (-b))
  let G := Kernel.gain z (exp (-t))
  have xp : 0 < X := lt_of_lt_of_le (mul_pos (by linarith) ps) lo
  have e := weyl_eq z (exp_pos (-b)).le (exp_lt_one_iff.mpr (by linarith))
  have w : 0 ≤ W := by
    unfold W
    linarith only [e,gain_nonneg z (exp_pos (-b)).le]
  have h : 0 ≤ F := by
    apply div_nonneg _ (by positivity)
    exact le_trans (mul_nonneg (mul_nonneg (by linarith) (gain_nonneg z (exp_pos _).le))
      (Nat.cast_nonneg _)) arc
  have g := gain_ratio he hs ht hts sep z
  rw [← e] at g
  have l : (1-ε)*G ≤ 2*((1-8*ε)*F) := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast length_positive hn : 0 < (lengthScale n:ℝ))
    refine arc.trans_eq ?_
    rw [show 2*((1-8*ε)*F)*(lengthScale n:ℝ) = F * (2*X) by unfold X; ring]
    exact (div_mul_cancel₀ _ (by positivity : 2*X ≠ 0)).symm
  have left : W ≤ (1-2*ε)*F := split_charge he hs w h g l
  have pay : W + ε*Sweep.V z d / 10^16 ≤ (1-ε)*F := by
    have y := mul_le_mul_of_nonneg_left (Sweep.V_le z bp hb cap) he.le
    have z' := mul_le_mul_of_nonneg_left (left.trans
      (mul_le_of_le_one_left h (by linarith))) he.le
    linarith only [left,y,z',mul_nonneg he.le h]
  have up : BandCeiling n d R S := fun k a b l u =>
    (band k a b l u).trans (mul_le_mul_of_nonneg_right (by linarith : 1+ε ≤ 2) pr.le)
  have r := split_reserve (f:=f) z (exp_pos (-t)).le he hs ps ha lo hi ref band
  have v := band_local z pd pr ref up test
  have cost : (s-R^2)/R^2*Sweep.U z d / 10^16 ≤
      Sweep.deficit z (exp (-t)) f S (lowEnd n) - (1-ε)*F := by
    have rp : 0 ≤ (s-R^2)/(16*s) := div_nonneg (sub_nonneg.mpr ha) (by positivity)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left v rp).trans r)
    have np : 0 ≤ Sweep.U z d := by unfold Sweep.U; positivity
    have q : 16*s/10^16 ≤ bandFactor * √(n:ℝ) := by
      linarith only [c,mul_le_mul_of_nonneg_right factor_lower (sqrt_nonneg (n:ℝ))]
    convert mul_le_mul_of_nonneg_right q
      (mul_nonneg (div_nonneg rp (sq_nonneg R)) np) using 1 <;> field_simp <;> ring
  change W + _ ≤ _
  linarith only [pay,cost]

#print axioms paid
end OPAC038.Gap
