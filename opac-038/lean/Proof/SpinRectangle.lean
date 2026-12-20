import SpinKernelPair

/-! Reflection at the top block and summation of the mixed rectangular
    differences. The coefficient bounds and analytic identities entering
    these steps are hypotheses. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace OPAC038.Torus.Iterated.Fitted.Spin
namespace Rectangle

/-- For the affine first variation only its values at 1 and -1 are needed. -/
theorem reflection {a β : ℂ} (h : a - β = conj (a + β)) :
    a.im = 0 ∧ β.re = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.add_re,
    Complex.sub_im,Complex.add_im] at hr hi
  constructor <;> linarith

theorem trace_modulus {a β : ℂ} (h : a - β = conj (a + β)) (t : ℝ) (z : ℂ) :
    ‖Complex.exp (β * t + z)‖ = ‖Complex.exp z‖ := by
  rw [Complex.norm_exp,Complex.norm_exp,Complex.add_re,Complex.mul_re,
    (reflection h).2,Complex.ofReal_im]
  simp

variable {ι : Type*} [Fintype ι]

/-- E is indexed by ordered pairs. One can take E and D to be zero on
    the diagonal and below it. The sum of row and column charges at each
    index controls every mixed term, without a new cardinality factor. -/
theorem mixed (E : ι → ι → ℂ) (D : ι → ι → ℝ) (Y : ι → ℝ) (b : ℝ)
    (hd : ∀ i j, 0 ≤ D i j)
    (he : ∀ i j, ‖E i j‖ ≤ D i j * (Y i * Y j))
    (h : ∀ i, (∑ j, D i j) + (∑ j, D j i) ≤ 2*b) :
    ‖∑ i, ∑ j, E i j‖ ≤ b * ∑ i, Y i ^ 2 := by
  have pt (i j : ι) : ‖E i j‖ ≤ (D i j * Y i^2 + D i j * Y j^2)/2 := by
    refine (he i j).trans ?_
    nlinarith only [mul_nonneg (hd i j) (sq_nonneg (Y i - Y j))]
  calc
    _ ≤ ∑ i, ∑ j, (D i j * Y i^2 + D i j * Y j^2)/2 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => pt i j)
    _ = ((∑ i, ∑ j, D i j * Y i^2) + (∑ i, ∑ j, D i j * Y j^2))/2 := by
      simp only [← sum_div, sum_add_distrib]
    _ = ∑ i, ((∑ j, D i j) + (∑ j, D j i)) * Y i^2 / 2 := by
      rw [sum_comm (f:=fun i j => D i j * Y j^2)]
      simp only [← sum_div, add_mul, sum_mul, sum_add_distrib]
    _ ≤ ∑ i, b * Y i^2 := by
      refine sum_le_sum fun i _ => ?_
      linarith only [mul_le_mul_of_nonneg_right (h i) (sq_nonneg (Y i))]
    _ = _ := (mul_sum _ _ _).symm

#print axioms reflection
#print axioms trace_modulus
#print axioms mixed
end Rectangle
end OPAC038.Torus.Iterated.Fitted.Spin

