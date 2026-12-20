import OutsideLaterChoice

/-!
# Cost of restoring the full later-block volume factor

At worst the inverse scale is exponential in the original block size.
The resulting charge is assessed only on the deleted labels. Both the
empty and the full retained lists are included.
-/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {L s v : ℝ}

def rawLaterChoice (a : Sample) (L s v : ℝ) (J : Deleted a)
    (i : Fin a.tail.length) : T (laterDim a i) → ℝ :=
  if removed (a:=a) J i.succ = 0 then fixedLater a L i.succ s
  else laterWeight (splitLater (a:=a) J i (kept_eq (a:=a) J i)) s L v

theorem rawLaterChoice_nonneg (a : Sample) (L s v : ℝ) (J : Deleted a)
    (i : Fin a.tail.length) (y : T (laterDim a i)) :
    0 ≤ rawLaterChoice a L s v J i y := by
  unfold rawLaterChoice
  split
  · apply Set.indicator_nonneg
    intro x _
    unfold unchanged
    apply mul_nonneg _ (exp_pos _).le
    unfold blockWeight
    split <;> exact Compact.Slice.weight_nonneg _ _
  · exact laterWeight_nonneg _ _ _ _ _

theorem laterChoice_eq (a : Sample) (L s v : ℝ) (J : Deleted a)
    (i : Fin a.tail.length) (y : T (laterDim a i)) :
    laterChoice a L s v J i y =
      rawLaterChoice a L s v J i y / s^(laterDim a i - removed (a:=a) J i.succ) := by
  unfold laterChoice rawLaterChoice
  split
  · rename_i hz
    rw [hz,Nat.sub_zero]
  · rfl

theorem restore_power {k m p : ℕ} (eq : p + m = k) (hs : 0 < s)
    (hl : exp (-(k:ℝ)) ≤ s) :
    s^p ≤ exp ((k:ℝ)*m) * s^k := by
  have hm := pow_le_pow_left₀ (exp_pos _).le hl m
  rw [← Real.exp_nat_mul,mul_neg,mul_comm (m:ℝ),exp_neg] at hm
  have h : 1 ≤ exp ((k:ℝ)*m)*s^m := by
    simpa only [mul_inv_cancel₀ (exp_pos _).ne'] using
      mul_le_mul_of_nonneg_left hm (exp_pos ((k:ℝ)*m)).le
  calc
    _ = 1 * s^p := (one_mul _).symm
    _ ≤ exp ((k:ℝ)*m)*s^m*s^p := mul_le_mul_of_nonneg_right h (pow_nonneg hs.le _)
    _ = _ := by rw [mul_assoc,mul_comm (s^m),← pow_add,eq]

theorem rawLaterChoice_le (J : Deleted a) (i : Fin a.tail.length)
    (hs : 0 < s) (hl : exp (-(laterDim a i:ℝ)) ≤ s) (y : T (laterDim a i)) :
    rawLaterChoice a L s v J i y ≤
      exp (fee a J i.succ) * s^(laterDim a i) * laterChoice a L s v J i y := by
  have key : a.fittedPlan.ks.get i.succ = laterDim a i := (suffix_size a i).symm
  rw [laterChoice_eq,fee,key]
  have h := restore_power (kept_eq (a:=a) J i) hs hl
  have n := rawLaterChoice_nonneg a L s v J i y
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (div_nonneg n (pow_nonneg hs.le _)))
  rw [mul_div_cancel₀ _ (pow_pos hs _).ne']

#print axioms rawLaterChoice_nonneg
#print axioms rawLaterChoice_le
end OPAC038.Torus.Iterated.Fitted.Outside
