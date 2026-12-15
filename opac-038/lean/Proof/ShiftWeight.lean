import ShiftNarrow
import ShiftScale
import ShiftCost

/-!
The contribution of the top monomial is part of the comparison. The
difference between the high-frequency degree and the number of boxes
in the first block is retained, including its sign.
-/
noncomputable section
open MeasureTheory Real Finset UnitAddTorus
namespace OPAC038.Shift
open Torus Tilt Tilt.Sweep Tilt.Moments Outlier Clipped
variable {N d J M n u r : ℕ} {H C : ℝ} {f : ℕ → ℕ}

/-- Absolute high-frequency product multiplied by the inverse monomial
on the equal-height top block, with a common rotation suppressed. -/
def topWeight (d J : ℕ) (f : ℕ → ℕ) (x : ℕ) (X s a : Fin N → ℝ) (Z : Fin r → ℂ) :=
  exp (-(x:ℝ) * ∑ i, s i) * rawProduct d J f X s a Z

theorem topWeight_nonneg (d J : ℕ) (f : ℕ → ℕ) (x : ℕ) (X s a : Fin N → ℝ)
    (Z : Fin r → ℂ) : 0 ≤ topWeight d J f x X s a Z :=
  mul_nonneg (exp_pos _).le (prod_nonneg fun _ _ => by positivity)

theorem weight_eq (pn : 0 < N) (d J : ℕ) (f : ℕ → ℕ) (x : ℕ) (X s a : Fin N → ℝ)
    (Z : Fin r → ℂ) :
    topWeight d J f x X s a Z =
    exp ((bandDegree d J f - (N:ℝ)*x)*avg s) *
      bandProduct d J f X (liftShift s) (liftShift a) (rescale s Z) := by
  rw [topWeight,raw_eq,← mul_assoc,← exp_add,← avg_mul pn]
  congr 2
  ring

/-- The arbitrary nonnegative factor W may be the product of all
normalised ordered Weyl factors touching a replaced node. -/
theorem weight_transfer (pn : 0 < N) {x : ℕ} {X Y s t a b : Fin N → ℝ}
    {A B : Fin r → ℂ} {W E L F G : ℝ}
    (pw : 0 ≤ W)
    (p : bandProduct d J f X (liftShift s) (liftShift a) (rescale s A) ≤
      exp (E + L) * bandProduct d J f Y (liftShift t) (liftShift b) (rescale t B))
    (charge : W * exp E ≤ exp F)
    (degree : |bandDegree d J f - (N:ℝ)*x| * |avg s - avg t| ≤ G) :
    W * topWeight d J f x X s a A ≤
      exp (F+L+G) * topWeight d J f x Y t b B := by
  let K := bandDegree d J f - (N:ℝ)*x
  have bnd : K*(avg s-avg t) ≤ G := by
    rw [← abs_mul] at degree
    exact (le_abs_self _).trans degree
  rw [weight_eq pn,weight_eq pn,← mul_assoc,← mul_assoc (exp (F+L+G))]
  apply (mul_le_mul_of_nonneg_left p (mul_nonneg pw (exp_pos _).le)).trans
  rw [← mul_assoc,exp_add E L,
    show W * exp (K * avg s) * (exp E * exp L) =
      W * exp E * (exp L * exp (K * avg s)) by ring]
  apply mul_le_mul_of_nonneg_right _ (band_nonneg _ _ _ _ _ _ _)
  apply (mul_le_mul_of_nonneg_right charge (by positivity : 0 ≤ exp L * exp (K*avg s))).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  unfold K at *
  linarith only [bnd]

theorem raw_narrow (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Estimates (index u) f) (pos : 0 < H) (size : H ≤ Saddle.T M)
    (U : T (Saddle.startBlock M)) (w : rad U ≤ radius M H/16)
    {s t a b : Fin (Saddle.startBlock M) → ℝ}
    (mv : Moves (inside (radius M H) U) (2*π*radius M H) s t a b)
    (hr : r ≤ M) {A B : Fin r → ℂ}
    (hA : ∀ i, ‖A i‖ ≤ exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4)))
    (hB : ∀ i, ‖B i‖ ≤ exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4))) :
    let R := radius M H
    let I := inside R U
    let X := offsets R U
    bandProduct (index u) (standard M) f X (liftShift s) (liftShift a) (rescale s A) ≤
      exp (exponent (index u) (standard M) f R X I + 1/(M:ℝ)) *
      bandProduct (index u) (standard M) f (Outlier.replace X I)
        (liftShift t) (liftShift b) (rescale t B) := by
  intro R I X
  have c : Cut R := top_cut h S pos size
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  have active : Active R U :=
    active_of_lt pn (w.trans_lt (by change R/16 < R/8;linarith [c.pos]))
  exact band_compare h S g pn (of_active c active) (top_small h S pos size)
    (fun k _ => mv.liftShift k) hr _ _ (top_rescale pn h S pos size mv.actualRad hA)
    (top_rescale pn h S pos size mv.refRad hB)

/-- Keep a full unit of exponential decay per label per node in
addition to an arbitrary charge C. -/
theorem absorb_error {m : ℕ} (pn : 0 < N) (pm : 1 ≤ m)
    (big : 1 ≤ M)
    {D : ℝ} (pd : 0 < D) (cap : D*(C+H+2) ≤ H^2) :
    C*N*m + (-((m:ℝ)*N*H^2)/D + 1/(M:ℝ) + m*N*H) ≤ -((N:ℝ)*m) := by
  have h1 : 1 ≤ (m:ℝ)*N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast pm) (by exact_mod_cast pn)
  have b : 1/(M:ℝ) ≤ 1 := (div_le_one (by linarith only [show 1 ≤ (M:ℝ) by exact_mod_cast big])).mpr
    (by exact_mod_cast big)
  have s := mul_le_mul_of_nonneg_left ((le_div_iff₀' pd).mpr cap)
    (show 0 ≤ (m:ℝ)*N by positivity)
  rw [← mul_div_assoc] at s
  rw [neg_div]
  linarith only [s,b,h1]

end OPAC038.Shift
