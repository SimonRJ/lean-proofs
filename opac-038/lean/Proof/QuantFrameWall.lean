import QuantFrameProduct

/-! Directed pairs in a block, including coincident retained nodes.
The exact wall identity never divides by a Weyl factor or a Jacobian.
Only positive real widths occur in the normalisation. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Clipped Outlier Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


namespace ExteriorProduct

variable {n : ℕ}

def weylBlock (A : Fin n → ℂ) :=
  ∏ i, ∏ j, if i = j then 1 else ‖1 - A i / A j‖

def retainedJac (B : Finset (Fin n)) (slope : Fin n → ℂ) :=
  ∏ i, if i ∈ B then 1 else ‖1 + slope i‖

def edgeRatios (τ : ℝ) (B : Finset (Fin n)) (A : Fin n → ℂ) :=
  ∏ i, ∏ j, if i ≠ j ∧ (i ∈ B ∨ j ∈ B) then ‖1 - A i / A j‖ / τ else 1

def directed (τ : ℝ) (B : Finset (Fin n)) (V slope : Fin n → ℂ) (i j : Fin n) : ℝ :=
  if i = j then (if i ∈ B then 1 else ‖1 + slope i‖)
  else if i ∈ B ∨ j ∈ B then τ else ‖1 - V i / V j‖

theorem directed_raw {τ : ℝ} (hτ : 0 < τ) (B : Finset (Fin n)) (V slope : Fin n → ℂ) :
    ‖∏ i, ∏ j, raw (τ:ℂ) B V slope i j‖ =
      ∏ i, ∏ j, directed τ B V slope i j := by
  rw [← upper_prod (directed τ B V slope)]
  simp_rw [norm_prod]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · by_cases e : i ∈ B ∨ j ∈ B
    · simp [raw,upper,directed,h,h.ne,h.ne.symm,e,e.symm,sq,abs_of_pos hτ]
    · have e' : ¬ (j ∈ B ∨ i ∈ B) := fun t => e t.symm
      simp [raw,upper,directed,h,h.ne,h.ne.symm,e,e']
  · by_cases e : i ∈ B <;> simp [raw,upper,directed,e]
  · simp [raw,upper,not_lt.mpr h.le,ne_of_gt h]

theorem wall_identity {τ : ℝ} (hτ : 0 < τ) (B : Finset (Fin n)) (A V slope : Fin n → ℂ)
    (same : ∀ i, i ∉ B → A i = V i) :
    weylBlock A * retainedJac B slope =
      edgeRatios τ B A * ‖∏ i, ∏ j, raw (τ:ℂ) B V slope i j‖ := by
  rw [directed_raw hτ,weylBlock,retainedJac,edgeRatios,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have d : (if i ∈ B then 1 else ‖1 + slope i‖) =
      ∏ j : Fin n, if i = j then (if i ∈ B then 1 else ‖1 + slope i‖) else 1 := by simp
  rw [d,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases e : i = j
  · simp [directed,e]
  by_cases t : i ∈ B ∨ j ∈ B
  · simp [directed,e,t,hτ.ne']
  · have hi := (not_or.mp t).1
    have hj := (not_or.mp t).2
    simp [directed,e,t,same _ hi,same _ hj]

end ExteriorProduct

namespace PreparedColumn
open ExteriorProduct

variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem top_edge_ratios :
    let g := p.safe.widths.geom U
    edgeRatios (topTau a f) (deletedIn a (g.deleted x) (first a)) (p.physicalTop U x) =
      scaledPairs (topTau a f) (g.frameX x) (p.frameRad U x) (p.frameArg U x) (g.frameI x) := by
  intro g
  rw [edgeRatios,scaledPairs]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  simp only [Geometry.frameI,mem_compl,not_not,g,p.frame_node U x]

theorem top_wall (p : PreparedColumn a f R) (s : Solution a f R) (x : Circles a) :
    let g := p.safe.widths.geom s.U
    let B := deletedIn a (g.deleted x) (first a)
    let slope := fun i => deriv (Coupled.ext (s.U.u (first a))) (g.savedEntry x (first a) i)
    weylBlock (p.physicalTop s.U x) * retainedJac B slope =
      scaledPairs (topTau a f) (g.frameX x) (p.frameRad s.U x) (p.frameArg s.U x) (g.frameI x) *
      ‖∏ i, ∏ j, raw ((fittedSource a f).width (first a)) B (p.referenceTop s.U x) slope i j‖ := by
  intro g B slope
  have ht := p.safe.widths.ht
  rw [topTurns,lt_div_iff₀ (by positivity),zero_mul] at ht
  rw [width_first,← p.top_edge_ratios s.U x]
  exact wall_identity ht B _ _ slope (fun i h => p.frame_retained s.U x i (mem_compl.mpr h))

end PreparedColumn

#print axioms ExteriorProduct.directed_raw
#print axioms ExteriorProduct.wall_identity
#print axioms PreparedColumn.top_edge_ratios
#print axioms PreparedColumn.top_wall
end OPAC038.Torus.Iterated.Fitted.Outside
