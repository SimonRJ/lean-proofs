import SpinCollision

/-!
# Normalised density in the actual block coordinates

The quotient uses only the regular factors of the Laurent polynomial, the
Jacobian and the ratios of the within-block and Gaussian factors.
Its arbitrary value on a collision is harmless: both original densities
vanish there. The off-diagonal criterion retains the full complex phase.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character Reflection EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r n : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}


variable {a : Sample} {D : Angles a} {s : Fin (tail a) → ℝ} {B L t c : ℝ}

def regularAt (f : ℕ → ℕ) (D : Angles a) (U : T (topDim a+1)) (V : T (tail a)) :=
  let C := D.contour (rank_eq a)
  regular a.n f a.row a.ks (C.radius (U,V)) (C.angle (U,V)) * C.jac (U,V)

def quotient (f : ℕ → ℕ) (D : Angles a) (t : ℝ) (s y : Fin (tail a) → ℝ)
    (x : Coord a (first a)) : ℂ :=
  let z := argument a t s y x
  let u := sourceAt a x y
  (wallAt D z.1 z.2 / (vand a u : ℂ)) * (regularAt f D z.1 z.2 / (gaussian a u : ℂ))

theorem split_zero (f : ℕ → ℕ) (D : Angles a) (t : ℝ) (s y : Fin (tail a) → ℝ)
    (x : Coord a (first a)) :
    let z := argument a t s y x
    pulled a f D t s y x 0 = wallAt D z.1 z.2 * regularAt f D z.1 z.2 := by
  unfold pulled rawF chart Stage.density
  rw [weight_split (row:=a.row) a.len,mul_assoc]
  rfl

theorem split_pulled (tie : Tied D s) (hf : Profile a.n f) (h1 : 1 ≤ f 1)
    (t : ℝ) (y : Fin (tail a) → ℝ) (x : Coord a (first a)) (b : UnitAddCircle) :
    pulled a f D t s y x b = (jointWeight a (sourceAt a x y) : ℂ) * quotient f D t s y x := by
  rw [pulled_rot D hf h1,split_zero,joint_eq,Complex.ofReal_mul]
  by_cases h : vand a (sourceAt a x y) = 0
  · rw [collision_zero tie t y x h,h]
    simp
  · have hv : (vand a (sourceAt a x y) : ℂ) ≠ 0 := by exact_mod_cast h
    have hg : (gaussian a (sourceAt a x y) : ℂ) ≠ 0 := by
      exact_mod_cast (gaussian_pos a (sourceAt a x y)).ne'
    dsimp only [quotient]
    field_simp
    ring

theorem factors_iff (tie : Tied D s) (hf : Profile a.n f) (h1 : 1 ≤ f 1)
    (H : LocalLog a B L (traceRegion D t)) :
    Factors f D t s c (byBlock a) H ↔
      ∀ y, (∀ k, |y k| < L) → ∀ x ∈ traceRegion D t, vand a (sourceAt a x y) ≠ 0 →
        quotient f D t s y x = (c:ℂ) * Complex.exp (H.Z (sourceAt a x y)) := by
  rw [factors_zero hf h1]
  constructor
  · intro p y hy x hx hv
    have ne : (jointWeight a (sourceAt a x y) : ℂ) ≠ 0 := by
      rw [joint_eq]
      exact_mod_cast mul_ne_zero (gaussian_pos a (sourceAt a x y)).ne' hv
    apply mul_left_cancel₀ ne
    rw [← split_pulled tie hf h1 t y x 0,p y hy x hx,LocalLog.value,
      Complex.real_smul,Complex.real_smul]
    exact mul_left_comm _ _ _
  · intro p y hy x hx
    rw [split_pulled tie hf h1,LocalLog.value,Complex.real_smul,Complex.real_smul]
    change _ = (c:ℂ) * ((jointWeight a (sourceAt a x y):ℂ) * _)
    by_cases hv : vand a (sourceAt a x y) = 0
    · simp only [joint_eq,hv,mul_zero,Complex.ofReal_zero,zero_mul]
    · rw [p y hy x hx hv,mul_left_comm]
      rfl

#print axioms split_zero
#print axioms split_pulled
#print axioms factors_iff
end OPAC038.Torus.Iterated.Fitted.Spin
