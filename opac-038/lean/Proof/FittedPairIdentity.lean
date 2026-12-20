import FittedMissing

/-!
# Recovering the fitted pair factors from the missing logarithm

All statements are undivided identities at collisions. The common
rotation cancels in a pair of nodes, so nodes are written in relative
angles. The deleted-pair product retains precisely the ordered terms
whose two labels survive.
-/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep WindowLaw Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def fittedNode (f : ℕ → ℕ) (U : Fields a R) (i : Index a) (x : ℂ) : ℂ :=
  Complex.exp (-((fittedSource a f).depth i : ℂ) +
    (((fittedSource a f).width i : ℂ) * (x + Coupled.ext (U.u i) x)) * Complex.I)

private theorem restore_dd (w : Widths a f R) (U : Fields a R) (i : Index a)
    {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    Complex.exp (Complex.log (1 + TransportFix.dd (Coupled.ext (U.u i)) x y)) =
      1 + TransportFix.dd (Coupled.ext (U.u i)) x y := by
  apply Complex.exp_log
  intro h
  have eq : TransportFix.dd (Coupled.ext (U.u i)) x y = -1 := by linear_combination h
  have b := fitted_dd_small w U i hx hy
  rw [eq,norm_neg,norm_one] at b
  norm_num at b

theorem missingLog_diagonal (w : Widths a f R) (U : Fields a R) (i : Index a)
    {x : ℂ} (hx : ‖x‖ ≤ R) :
    Complex.exp (missingLog f U i x x) = 1 + deriv (Coupled.ext (U.u i)) x := by
  rw [missingLog,Complex.exp_add,restore_dd w U i hx hx]
  simp [FiniteSource.sineLog,TransportFix.dd]

private theorem sine_restore {t : ℂ} (ht : ‖t‖ ≤ 1/100) :
    t * Complex.exp (if t = 0 then 0 else Complex.log (Complex.sin t / t)) = Complex.sin t := by
  by_cases hz : t = 0
  · simp [hz]
  have ne : Complex.sin t / t ≠ 0 := by
    intro h
    have b := (FiniteSource.sine_ratio_close ht hz).trans ht
    rw [h,zero_sub,norm_neg,norm_one] at b
    norm_num at b
  rw [if_neg hz,Complex.exp_log ne,mul_div_cancel₀ _ hz]

private theorem sine_wall (t : ℂ) :
    4 * Complex.sin t ^ 2 =
      (1 - Complex.exp ((2*t)*Complex.I)) * (1 - Complex.exp (-(2*t)*Complex.I)) := by
  have q : Complex.exp ((2*t)*Complex.I) * Complex.exp (-(2*t)*Complex.I) = 1 := by
    rw [← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero]
  have c := Complex.cos_two_mul t
  rw [Complex.cos_sq', Complex.cos] at c
  linear_combination -q + 2*c

theorem missingLog_pair (w : Widths a f R) (U : Fields a R) (i : Index a)
    {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ((fittedSource a f).width i : ℂ)^2 * (x-y)^2 * Complex.exp (2*missingLog f U i x y) =
      (1 - fittedNode f U i x / fittedNode f U i y) *
      (1 - fittedNode f U i y / fittedNode f U i x) := by
  let b := ((fittedSource a f).width i : ℂ)
  let z := Coupled.ext (U.u i)
  let t := b * ((x + z x) - (y + z y)) / 2
  have st : ‖t‖ ≤ 1/100 := fitted_sine_small w U i hx hy
  have s : t * Complex.exp ((fittedSource a f).sineLog i (x + z x) (y + z y)) =
      Complex.sin t := sine_restore st
  have dd : b * (x-y) * (1 + TransportFix.dd z x y) = 2*t := by
    unfold t
    linear_combination b * (TransportFix.recover z x y)
  have pair : b * (x-y) * Complex.exp (missingLog f U i x y) = 2*Complex.sin t := by
    rw [missingLog,Complex.exp_add,restore_dd w U i hx hy,← mul_assoc,dd,mul_assoc 2,s]
  have ratios :
      fittedNode f U i x / fittedNode f U i y = Complex.exp ((2*t)*Complex.I) ∧
      fittedNode f U i y / fittedNode f U i x = Complex.exp (-(2*t)*Complex.I) := by
    constructor <;> rw [fittedNode,fittedNode,← Complex.exp_sub] <;> congr 1 <;>
      unfold t b z <;> ring
  rw [ratios.1,ratios.2,← sine_wall,two_mul (missingLog f U i x y),Complex.exp_add]
  change b^2 * (x-y)^2 * _ = _
  linear_combination (b * (x-y) * Complex.exp (missingLog f U i x y) + 2*Complex.sin t) * pair

theorem missingLog_symm (f : ℕ → ℕ) (U : Fields a R) (i : Index a) (x y : ℂ) :
    missingLog f U i x y = missingLog f U i y x := by
  rw [missingLog,missingLog,TransportFix.dd_symm]
  congr 1
  let X := x + Coupled.ext (U.u i) x
  let Y := y + Coupled.ext (U.u i) y
  let t := ((fittedSource a f).width i : ℂ) * (X-Y) / 2
  have eq : ((fittedSource a f).width i : ℂ) * (Y-X) / 2 = -t := by unfold t; ring
  change (fittedSource a f).sineLog i X Y = (fittedSource a f).sineLog i Y X
  simp only [FiniteSource.sineLog,eq,neg_eq_zero,Complex.sin_neg,neg_div_neg_eq]
  rfl

theorem missingLog_pair_ordered (w : Widths a f R) (U : Fields a R) (i : Index a)
    {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ((fittedSource a f).width i : ℂ)^2 * (x-y)^2 *
      (Complex.exp (missingLog f U i x y) * Complex.exp (missingLog f U i y x)) =
      (1 - fittedNode f U i x / fittedNode f U i y) *
      (1 - fittedNode f U i y / fittedNode f U i x) := by
  rw [missingLog_symm f U i y x,← Complex.exp_add,← two_mul]
  exact missingLog_pair w U i hx hy

theorem defect_exp (J : Deleted a) (L : LogPairs a) :
    Complex.exp ((∑ i, ∑ v, ∑ q, L i v q) - defect a J L) =
      ∏ i, ∏ v, ∏ q, if v ∈ deletedIn a J i ∨ q ∈ deletedIn a J i
        then 1 else Complex.exp (L i v q) := by
  simp only [defect,eraseLog,← sum_sub_distrib,Complex.exp_sum]
  refine prod_congr rfl fun i _ => prod_congr rfl fun v _ => prod_congr rfl fun q _ => ?_
  split <;> simp

#print axioms missingLog_diagonal
#print axioms missingLog_pair
#print axioms missingLog_symm
#print axioms missingLog_pair_ordered
#print axioms defect_exp

end OPAC038.Torus.Iterated.Fitted.Outside

