import QuantPairIdeal
import QuantHeightCost

/-! Simultaneous cancellation of the linear and quadratic terms
using the fitted heights and the actual integral defining each width. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference

theorem jet_cancel_scalar {N A m₁ m₂ h d σ : ℂ} (z : ℂ)
    (hn : N ≠ 0) (linear : h*d*N + A*N = m₁)
    (quadratic : σ^2 * (m₂ - A*N) = N^2) :
    z^2/2 + (-Complex.I*h*(d*σ)*z/N) +
      (Complex.I*(σ*z)*m₁ - (σ*z)^2/2*m₂) / N^2 +
      A/N * (-Complex.I*(σ*z)+(σ*z)^2/2) = 0 := by
  rw [← linear]
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  rw [mul_zero]
  have e1 (x : ℂ) : N^2*(x/N)=N*x := by rw [pow_two,mul_assoc,mul_div_cancel₀ _ hn]
  have e2 (x : ℂ) : N^2*(x/N^2)=x := mul_div_cancel₀ _ (pow_ne_zero _ hn)
  have e3 (x : ℂ) : N^2*(A/N*x)=N*A*x := by rw [←mul_assoc,e1]
  calc
    _ = -(z^2/2)*(σ^2*(m₂-A*N)-N^2) := by
      rw [mul_add,mul_add,mul_add,e3,e2,e1]
      ring
    _ = 0 := by rw [quadratic,sub_self,mul_zero]

theorem fitted_linear_identity (a : Sample) (i : Fin a.tail.length) :
    Saddle.rawHeight a.M a.tail.length (i.val+1) (laterBefore a i) (laterDim a i) *
      laterDepth a i * laterDim a i + (laterBefore a i:ℝ) * laterDim a i =
      (a.M:ℝ)/Saddle.alpha * Real.log (1+laterRatio a i) := by
  have hp : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have b : 0 < (laterDim a i:ℝ) := by exact_mod_cast (laterRank a i).2.1
  have al : 0 < Saddle.alpha := by linarith only [Saddle.alpha_bounds.1]
  have h := Saddle.saddle_identity (fitted_valid_step a i) (l:=i.val+1) (by omega) a.tail.length
  unfold laterDepth laterRatio
  calc
    _ = (Saddle.rawHeight a.M a.tail.length (i.val+1) (laterBefore a i) (laterDim a i) *
         (Saddle.delta a.M a.tail.length (i.val+1) * laterBefore a i) + (laterBefore a i:ℝ)^2)
         * ((laterDim a i:ℝ)/laterBefore a i) := by field_simp;ring
    _ = _ := by rw [h]; field_simp;ring

theorem fitted_quadratic_identity (a : Sample) (i : Fin a.tail.length) :
    laterSigma a widthJ i ^ 2 *
      ((a.M:ℝ)/Saddle.alpha * widthJ (laterRatio a i) - (laterBefore a i:ℝ) * laterDim a i)
        = (laterDim a i:ℝ)^2 := by
  have pos := (laterSigma_bounds a i widthJ widthJ_bounds (Bands.sharp_rank a)).1
  change (Real.sqrt ((laterDim a i:ℝ)^2 / laterDenom a widthJ i))^2 * laterDenom a widthJ i = _
  rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ pos.ne']

theorem fitted_jet_cancel (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) (z : ℂ) :
    let s := fittedSource a f
    z^2/2 + (-Complex.I*(Saddle.rawHeight a.M a.tail.length (i.val+1)
      (laterBefore a i) (laterDim a i):ℂ) * (s.width i.succ:ℂ) * z / s.size i.succ) +
      powerIdeal a i z + pairQuadratic a i z = 0 := by
  have h1 := congrArg Complex.ofReal (fitted_linear_identity a i)
  have h2 := congrArg Complex.ofReal (fitted_quadratic_identity a i)
  push_cast at h1 h2
  have np : (laterDim a i:ℂ) ≠ 0 := by
    exact_mod_cast (show laterDim a i ≠ 0 by have := (laterRank a i).2.1; omega)
  dsimp only [powerIdeal,jetAt,pairQuadratic]
  rw [width_later,jet_later_size]
  push_cast
  exact jet_cancel_scalar z np h1 h2

#print axioms jet_cancel_scalar
#print axioms fitted_linear_identity
#print axioms fitted_quadratic_identity
#print axioms fitted_jet_cancel
end OPAC038.Torus.Iterated.Fitted.Outside

