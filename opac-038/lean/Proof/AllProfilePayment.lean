import AllProfileRadius
import AllProfileDeficit

/-! Variable-gap interblock payment. A fraction of the low power deficit
covers the Weyl logarithm; the two reserved fractions cover the angular
costs. The reserve stays positive for every fixed γ strictly below one. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Chord Arc Comparison Sweep
variable {n K : ℕ} {S : ℕ → ℂ} {f : ℕ → ℕ} {ε d t b R : ℝ}

def paymentFactor (ε : ℝ) := ε * min (1/16) bandFactor

theorem paymentFactor_pos (he : 0 < ε) : 0 < paymentFactor ε :=
  mul_pos he (lt_min (by norm_num) bandFactor_pos)

theorem split_charge {W F G : ℝ} (he : 0 < ε) (hs : ε ≤ 1/100)
    (hw : 0 ≤ W) (hf : 0 ≤ F)
    (close : (1-3*ε)*(2*W) ≤ G)
    (pay : (1-ε)*G ≤ 2*((1-8*ε)*F)) :
    W ≤ (1-2*ε)*F := by
  have v : (1-4*ε)*W ≤ (1-8*ε)*F := by
    linarith only [mul_le_mul_of_nonneg_left close (by linarith : 0 ≤ 1-ε),pay,
      mul_nonneg (sq_nonneg ε) hw]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-4*ε)
  linarith only [v,mul_nonneg he.le hf,mul_nonneg (sq_nonneg ε) hf]

theorem pair_payment (hn : 0 < n) (he : 0 < ε) (hs : ε ≤ 1/100)
    (ht : 0 < t) (hts : t ≤ ε) (sep : (1-ε)*t ≤ b) (cap : b ≤ 2*d)
    (hb : b ≤ 1/2) (pr : 0 < R) (z : Arc.C)
    (ref : TraceRange n ε S) (band : BandCeiling n d R S)
    (arc : (1-ε)*Kernel.gain z (exp (-t)) * (lengthScale n:ℝ) ≤
      Comparison.chargeSum z (exp (-t)) f (lowEnd n))
    (test : exp (-4)*angleConstant*√(n:ℝ)*(min 1 (‖z.val-1‖/d))^2 ≤
      ∑ k ∈ (Icc 1 (lowEnd n)).filter (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d),
        (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(D z.val k)^2) :
    weylLog z (exp (-b)) + paymentFactor ε * (Sweep.V z d + √(n:ℝ)/R^2 * Sweep.U z d) ≤
      Sweep.deficit z (exp (-t)) f S (lowEnd n) := by
  have bp := lt_of_lt_of_le (mul_pos (by linarith : 0 < 1-ε) ht) sep
  have pd : 0 < d := by linarith
  let F := Sweep.deficit z (exp (-t)) f S (lowEnd n)
  let W := weylLog z (exp (-b))
  let G := Kernel.gain z (exp (-t))
  have e := weyl_eq z (exp_pos (-b)).le (exp_lt_one_iff.mpr (by linarith))
  have w : 0 ≤ W := by
    unfold W
    linarith only [e,gain_nonneg z (exp_pos (-b)).le]
  have h : 0 ≤ F := sum_nonneg fun i _ => term_nonneg z (exp_pos _).le _
  have g := gain_ratio he hs ht hts sep z
  rw [← e] at g
  have l : (1-ε)*G ≤ 2*((1-8*ε)*F) := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast length_positive hn : 0 < (lengthScale n:ℝ))
    exact (arc.trans (log_payment z ref _ (exp_pos _).le)).trans_eq (by unfold F;ring)
  have left : W ≤ (1-2*ε)*F := split_charge he hs w h g l
  have v : min ((1:ℝ)/16) bandFactor * Sweep.V z d ≤ F := by
    have vp : 0 ≤ Sweep.V z d := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) vp).trans ?_
    have win : W ≤ F := left.trans (mul_le_of_le_one_left h (by linarith))
    have b' : Sweep.V z d ≤ 16*W := Sweep.V_le z bp hb cap
    linarith only [b',win]
  have m : min ((1:ℝ)/16) bandFactor * (√(n:ℝ)/R^2*Sweep.U z d) ≤ F :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by unfold Sweep.U; positivity)).trans
      (band_payment z pd pr ref band test)
  change W + paymentFactor ε * _ ≤ F
  rw [paymentFactor,mul_assoc,mul_add]
  linarith only [left,mul_le_mul_of_nonneg_left (add_le_add v m) he.le]

#print axioms paymentFactor_pos
#print axioms pair_payment
end OPAC038.Tilt.ExactDegree
