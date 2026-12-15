import ShiftWeight
import ShiftWeyl
import ShiftLabels

/-!
A frame records the two lists in one outlier comparison. It contains
only geometric data, including the small displacements and the depth
of the later nodes. It contains no assumption about sums or integrals.
-/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Torus Tilt Tilt.Sweep Tilt.Moments Outlier Clipped
variable {N d J M n u r x : ℕ} {H : ℝ} {f : ℕ → ℕ}

structure Frame (M : ℕ) (H : ℝ) (r : ℕ) where
  X : Fin (Saddle.startBlock M) → ℝ
  I : Finset (Fin (Saddle.startBlock M))
  s : Fin (Saddle.startBlock M) → ℝ
  t : Fin (Saddle.startBlock M) → ℝ
  a : Fin (Saddle.startBlock M) → ℝ
  b : Fin (Saddle.startBlock M) → ℝ
  A : Fin r → ℂ
  B : Fin r → ℂ
  hr : r ≤ M
  mv : Moves I (2*π*radius M H) s t a b
  depthA : ∀ i, ‖A i‖ ≤ exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4))
  depthB : ∀ i, ‖B i‖ ≤ exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4))
  geometry :
    (∃ U : T (Saddle.startBlock M), rad U ≤ radius M H/16 ∧
      X = offsets (radius M H) U ∧ I = inside (radius M H) U) ∨
    (radius M H/16 < rad (turns X) ∧ I = ∅ ∧ t = 0 ∧ b = 0)

namespace Frame

def actual (p : Frame M H r) (d : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  touched M p.X p.s p.a p.I * topWeight d (standard M) f x p.X p.s p.a p.A

def reference (p : Frame M H r) (d : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  topWeight d (standard M) f x (Outlier.replace p.X p.I) p.t p.b p.B

def m (p : Frame M H r) := p.Iᶜ.card

theorem actual_nn (p : Frame M H r) (d : ℕ) (f : ℕ → ℕ) (x : ℕ) :
    0 ≤ p.actual d f x :=
  mul_nonneg (touched_nonneg _ _ _ _ _) (topWeight_nonneg _ _ _ _ _ _ _ _)

theorem ref_nn (p : Frame M H r) (d : ℕ) (f : ℕ → ℕ) (x : ℕ) :
    0 ≤ p.reference d f x := topWeight_nonneg _ _ _ _ _ _ _ _

theorem narrow_charge (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (hf : Profile n f) (g : Estimates (index u) f)
    (large : 10^9 ≤ H) (size : H ≤ Saddle.T M) (p : Frame M H r)
    (U : T (Saddle.startBlock M)) (w : rad U ≤ radius M H/16)
    (eX : p.X = offsets (radius M H) U) (eI : p.I = inside (radius M H) U) :
    touched M p.X p.s p.a p.I *
      bandProduct (index u) (standard M) f p.X (liftShift p.s) (liftShift p.a) (rescale p.s p.A) ≤
      exp (-((p.m:ℝ)*Saddle.startBlock M*H^2)/10737418240 + 1/(M:ℝ)) *
      bandProduct (index u) (standard M) f (Outlier.replace p.X p.I)
        (liftShift p.t) (liftShift p.b) (rescale p.t p.B) := by
  have mv := p.mv
  rw [eI] at mv
  have q := raw_narrow h S g (by linarith : 0 < H) size U w mv p.hr p.depthA p.depthB
  have b := narrow_weyl h S hf g large size U p.s p.a p.mv.actualRad p.mv.actualArg
  dsimp only at q b
  rw [m,eI,eX]
  apply (mul_le_mul_of_nonneg_left q (touched_nonneg _ _ _ _ _)).trans
  rw [← mul_assoc,exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (band_nonneg _ _ _ _ _ _ _)
  rw [exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact b.trans (Real.exp_le_exp.mpr (by
    linarith only [show 0 ≤ ((inside (radius M H) U)ᶜ.card:ℝ)*Saddle.startBlock M*H^2 by positivity]))

theorem charged_transfer (p : Frame M H r)
    (charge : touched M p.X p.s p.a p.I *
      bandProduct d (standard M) f p.X (liftShift p.s) (liftShift p.a) (rescale p.s p.A) ≤
      exp (-((p.m:ℝ)*Saddle.startBlock M*H^2)/10737418240 + 1/(M:ℝ)) *
      bandProduct d (standard M) f (Outlier.replace p.X p.I)
        (liftShift p.t) (liftShift p.b) (rescale p.t p.B))
    (price : |bandDegree d (standard M) f - (Saddle.startBlock M:ℝ)*x| *
        |avg p.s - avg p.t| ≤ p.m*Saddle.startBlock M*H) :
    p.actual d f x ≤ exp (-((p.m:ℝ)*Saddle.startBlock M*H^2)/10737418240 +
      1/(M:ℝ) + p.m*Saddle.startBlock M*H) * p.reference d f x := by
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  let D := bandDegree d (standard M) f - (Saddle.startBlock M:ℝ)*x
  have pr : D*(avg p.s-avg p.t) ≤ p.m*Saddle.startBlock M*H := by
    rw [← abs_mul] at price
    exact (le_abs_self _).trans price
  rw [actual,reference,weight_eq pn,weight_eq pn,mul_left_comm,← mul_assoc (exp (_ + _ + _))]
  apply (mul_le_mul_of_nonneg_left charge (exp_pos _).le).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (band_nonneg _ _ _ _ _ _ _)
  rw [← exp_add,← exp_add,exp_le_exp]
  unfold D at pr
  linarith only [pr]

end Frame
end OPAC038.Shift
