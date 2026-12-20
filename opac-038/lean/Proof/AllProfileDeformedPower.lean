import AllProfileNodeProduct

/-! Identify the normalized finite-source expression with the
unnormalized sum of physical powers at every active frequency. -/
noncomputable section
open Filter Real Finset Topology MeasureTheory
namespace OPAC038.AllScale
open Coupled
variable {D : ℝ} {ι κ : Type}

def actualNode (s : FiniteSource ι κ) (u : ι → Disk D) (j : ι) (y : ℂ) :=
  Complex.exp (-(s.depth j : ℂ) + Complex.I * (s.width j:ℂ) * FiniteSource.node u j y)

theorem actualNode_norm (s : FiniteSource ι κ) (u : ι → Disk D) (j : ι) (y : ℂ) :
    ‖actualNode s u j y‖ = exp (-nodeDepth s u j y) := node_modulus s u j y

variable [Fintype ι]

theorem sum_weight (s : FiniteSource ι κ) (k : κ) :
    (∑ j, s.weight k j) = (s.aligned k:ℂ) := by
  simp only [FiniteSource.weight_real,FiniteSource.aligned,Complex.ofReal_sum]

theorem weight_shift (s : FiniteSource ι κ) (u : ι → Disk D) (k : κ)
    (p : 0 < s.aligned k) (j : ι) (y : ℂ) :
    s.weight k j + (s.aligned k:ℂ) * s.A k j (FiniteSource.node u j y) =
    (s.size j:ℂ) * actualNode s u j y ^ (s.frequency k) := by
  have q : (s.aligned k:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [FiniteSource.A,sum_weight,← mul_assoc,mul_div_cancel₀ _ q,
    actualNode,← Complex.exp_nat_mul,mul_add,Complex.exp_add,FiniteSource.weight]
  rw [show (s.frequency k:ℂ) * -(s.depth j:ℂ) =
      -(s.frequency k:ℂ) * (s.depth j:ℂ) by ring,
    show (s.frequency k:ℂ)*(Complex.I * (s.width j:ℂ) * FiniteSource.node u j y) =
      Complex.I * (s.frequency k:ℂ) * (s.width j:ℂ) * FiniteSource.node u j y by ring]
  ring

theorem shifted_moment (s : FiniteSource ι κ)
    (laws : ι → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)]
    (hd : 1 ≤ D) (supp : ∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ D)
    (u : ι → Disk D) (bu : ‖u‖ ≤ 1/8) (k : κ) (p : 0 < s.aligned k) :
    (s.aligned k:ℂ) * s.P laws u k =
      ∑ j, ∫ y, (s.size j:ℂ) * actualNode s u j y ^ (s.frequency k) ∂laws j := by
  rw [FiniteSource.P,mul_add,mul_one,Finset.mul_sum]
  conv_lhs => lhs; rw [← sum_weight]
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have a := FiniteSource.int_shift hd (supp j) u bu j (s.continuous_A k j).continuousOn
  have q : (∫ _ : ℂ, s.weight k j ∂laws j) = s.weight k j := by simp
  rw [← integral_const_mul,← q,← integral_add (integrable_const _) (a.const_mul _)]
  exact integral_congr_ae (Filter.Eventually.of_forall (weight_shift s u k p j))

theorem deformed_power (n : ℕ) (t row : List ℕ) (f : ℕ → ℕ)
    (laws : Labels n t → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)]
    (hd : 1 ≤ D) (supp : ∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ D)
    (u : Labels n t → Disk D) (bu : ‖u‖ ≤ 1/8) (k : ↥(active n f)) :
    let s := source n t row f
    deformed n t row f laws u k.val =
      ∑ j, ∫ y, (s.size j:ℂ) * actualNode s u j y ^ k.val ∂laws j := by
  intro s
  rw [deformed_active]
  exact shifted_moment s laws hd supp u bu k (radial_positive n t k.val)

#print axioms deformed_power
end OPAC038.AllScale

