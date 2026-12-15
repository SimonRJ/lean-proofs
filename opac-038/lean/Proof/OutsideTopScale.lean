import OutsideTopChoice

/-!
# Cost of removing angular scales at the top

The number of lost real dimensions is the number of deleted labels
except when the entire top is gone. In that case the free rotation
was already integrated and only N-1 dimensions are charged.
-/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.Volume Stage.ClippedProduct Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {t L u : ℝ}

def rawTopChoice (D : Angles a) (L t u : ℝ) (J : Deleted a) : T (topDim a+1) → ℝ :=
  let m := removed (a:=a) J (first a)
  let d := top a - m - 1
  if m = 0 then fixedTop D L t
  else if m = top a then wideAngular (topDim a+1) L u
  else if h : d+1+m = top a ∧ 9*top a ≤ 10*(d+1) then
    topAngular D (splitTop (a:=a) J h.1) t L u
  else 0

theorem rawTopChoice_nn (D : Angles a) (L t u : ℝ) (J : Deleted a) (y : T (topDim a+1)) :
    0 ≤ rawTopChoice D L t u J y := by
  unfold rawTopChoice
  split
  · apply Set.indicator_nonneg _ y
    intro x _
    unfold unchanged
    apply mul_nonneg _ (exp_pos _).le
    unfold blockWeight
    split <;> exact Compact.Slice.weight_nonneg _ _
  · split
    · exact wideAngular_nn _ _ _ _
    · split
      · exact topAngular_nn _ _ _ _ _ _
      · exact le_rfl

theorem scale_gap {k q d m : ℕ} (ht : 0 < t) (floor : exp (-(k:ℝ)) ≤ t)
    (keep : d ≤ q) (drop : q ≤ d + m) :
    topScale t d ≤ exp ((k:ℝ)*m) * topScale t q := by
  let r := q-d
  have eq : d+r=q := by unfold r; omega
  have le : (r:ℝ) ≤ m := by exact_mod_cast (show r ≤ m by omega)
  have b : 1 ≤ exp ((k:ℝ)*m) * t^r := by
    calc
      _ = exp ((k:ℝ)*r) * exp (-(k:ℝ))^r := by
        rw [← Real.exp_nat_mul,← Real.exp_add,
          show (k:ℝ)*r + (r:ℝ)* -(k:ℝ) = 0 by ring,Real.exp_zero]
      _ ≤ _ := mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (by positivity)))
        (pow_le_pow_left₀ (exp_pos _).le floor r) (by positivity) (exp_pos _).le
  unfold topScale
  calc
    _ ≤ ((q:ℝ)+1) * t^d := mul_le_mul_of_nonneg_right
      (add_le_add_right (by exact_mod_cast keep : (d:ℝ) ≤ q) _) (by positivity)
    _ ≤ ((q:ℝ)+1) * t^d * (exp ((k:ℝ)*m) * t^r) :=
      le_mul_of_one_le_right (by positivity) b
    _ = _ := by rw [← eq,pow_add]; ring

theorem rawTopChoice_le (D : Angles a) (J : Deleted a) (ht : 0 < t)
    (floor : exp (-(top a:ℝ)) ≤ t) (y : T (topDim a+1)) :
    rawTopChoice D L t u J y ≤
      exp (fee a J (first a)) * topScale t (topDim a) * topChoice D L t u J y := by
  have hk : topDim a + 1 = top a := dim_top a
  have hf : fee a J (first a) = (top a:ℝ) * removed (a:=a) J (first a) := rfl
  have pos (d : ℕ) : 0 < topScale t d := by unfold topScale; positivity
  unfold rawTopChoice topChoice
  rw [hf]
  split
  · rename_i hm
    rw [hm,Nat.cast_zero,mul_zero,exp_zero,one_mul,mul_div_cancel₀ _ (pos _).ne']
  · split
    · rename_i h
      have b := scale_gap (d:=0) (q:=topDim a) (m:=removed (a:=a) J (first a))
        ht floor (Nat.zero_le _) (by omega)
      simp only [topScale,Nat.cast_zero,zero_add,pow_zero,mul_one] at b
      exact le_mul_of_one_le_left (wideAngular_nn _ _ _ _) b
    · split
      · rename_i h
        let d := top a - removed (a:=a) J (first a) - 1
        have b := scale_gap (d:=d) (q:=topDim a) (m:=removed (a:=a) J (first a))
          ht floor (by unfold d; omega) (by unfold d; omega)
        apply le_trans _ (mul_le_mul_of_nonneg_right b
          (div_nonneg (topAngular_nn D _ t L u y) (pos d).le))
        rw [mul_div_cancel₀ _ (pos d).ne']
      · simp

#print axioms scale_gap
#print axioms rawTopChoice_nn
#print axioms rawTopChoice_le
end OPAC038.Torus.Iterated.Fitted.Outside

