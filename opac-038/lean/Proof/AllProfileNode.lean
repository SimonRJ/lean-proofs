import AllProfileEdge

/-! Physical node depths for the finite source. The displacement
entering a node need not agree with the reference displacement. -/
noncomputable section
open Filter Real Finset Topology MeasureTheory
namespace OPAC038.AllScale
open Tilt.ExactDegree Tilt.Arc Tilt.Comparison Tilt.Sweep
open Coupled Reduction WindowLaw Tilt.Layout
variable {γ D : ℝ} {ι κ : Type} [Fintype ι]

def nodeDepth (s : FiniteSource ι κ) (u : ι → Disk D) (j : ι) (x : ℂ) :=
  s.depth j + s.width j * (FiniteSource.node u j x).im

omit [Fintype ι] in
theorem node_modulus (s : FiniteSource ι κ) (u : ι → Disk D) (j : ι) (x : ℂ) :
    ‖Complex.exp (-(s.depth j : ℂ) + Complex.I * (s.width j:ℂ) * FiniteSource.node u j x)‖ =
      exp (-nodeDepth s u j x) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [nodeDepth,Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem node_delta (s : FiniteSource ι κ) (u : ι → Disk D) (bu : ‖u‖ ≤ 1/8)
    (j : ι) {x : ℂ} (hx : ‖x‖ ≤ D) :
    |nodeDepth s u j x - s.depth j| ≤ s.amplitude D j := by
  have b : ‖FiniteSource.node u j x‖ ≤ D+1 :=
    (norm_add_le _ _).trans (by linarith only [hx,Coupled.size bu j x])
  rw [nodeDepth,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans b) (abs_nonneg _)

theorem node_bounds (hg : 0 < γ) (hu : γ < 1) (hd : 0 ≤ D) :
    ∀ᶠ n in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ (row : List ℕ) f, Profile n f → rejected n f = false →
      ∀ i : Fin (B n :: t).length, ∀ j : Labels n t, j < i.succ →
      ∀ v : Labels n t → Disk D, ‖v‖ ≤ 1/8 →
      ∀ x y : ℂ, ‖x‖ ≤ D → ‖y‖ ≤ D →
      let s := source n t row f
      |nodeDepth s v i.succ x - s.depth i.succ| ≤ s.depth i.succ / 4 ∧
      |nodeDepth s v j y| ≤ tolerance γ * s.depth i.succ / 4 := by
  filter_upwards [hierarchy hg hu hd,edge_amplitudes hg hu hd] with n h a
  intro t p row f hf ok i j lt v bv x y hx hy s
  obtain ⟨l,b⟩ := a t p row f hf ok i j lt
  refine ⟨(node_delta s v bv i.succ hx).trans l,?_⟩
  have z := h t p row f hf ok
  have q : 0 ≤ s.depth j := by
    by_cases e : j = s.top
    · rw [e,z.topZero]
    exact (z.depth j e).le
  have m := abs_le.mp (node_delta s v bv j hy)
  have w : |nodeDepth s v j y| ≤ s.depth j + s.amplitude D j :=
    abs_le.mpr ⟨by linarith only [q,m.1],by linarith only [m.2]⟩
  exact w.trans b

#print axioms node_modulus
#print axioms node_bounds
end OPAC038.AllScale

