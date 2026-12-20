import QuantAngularSaved
import QuantDepthNodes

/-! Only pairs in the same block occur in the remaining signed
difference, and only if at least one of their endpoints was deleted. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


theorem incident_exact (a : Sample) (J : Deleted a) :
    Pairs.incident (physicalDeleted a J) (crossPairs a J) =
      univ.filter fun e : Pairs.Edge (WindowLaw.rank a.row) =>
        (physicalLabel a e.1).1 = (physicalLabel a e.2).1 ∧
        (physicalLabel a e.1 ∈ J ∨ physicalLabel a e.2 ∈ J) := by
  ext e
  have flip : e ∈ (crossPairs a J).image Prod.swap ↔ e.swap ∈ crossPairs a J := by
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact hu
    · exact fun h => mem_image.mpr ⟨e.swap,h,rfl⟩
  rw [Pairs.incident,mem_filter,mem_compl,Pairs.both,mem_union,flip]
  simp only [physicalDeleted,crossPairs,mem_filter,mem_univ,true_and,Prod.fst_swap,Prod.snd_swap]
  constructor
  · rintro ⟨h,c⟩
    exact ⟨le_antisymm (not_lt.mp fun h' => h (Or.inl ⟨h',c⟩))
      (not_lt.mp fun h' => h (Or.inr ⟨h',c.symm⟩)),c⟩
  · rintro ⟨h,c⟩
    exact ⟨fun z => z.elim (fun q => (ne_of_lt q.1) h.symm) (fun q => (ne_of_lt q.1) h),c⟩

theorem physicalDeleted_card (a : Sample) (J : Deleted a) :
    (physicalDeleted a J).card = J.card := by
  have h : (physicalDeleted a J).image (physicalEquiv a) = J := by
    ext q
    constructor
    · intro hq
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hk).2
    · intro hq
      obtain ⟨k,rfl⟩ := (physicalEquiv a).surjective q
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hq⟩,rfl⟩
  exact (card_image_of_injective _ (physicalEquiv a).injective).symm.trans (congrArg card h)

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def deletedPositions := physicalDeleted a ((p.safe.widths.geom U).deleted x)

theorem physical_kept (k : Fin (WindowLaw.rank a.row)) (hk : k ∉ p.deletedPositions U x) :
    Damping.node (p.physicalRadius U x) (p.physicalAngle U x) k =
      Damping.node (p.savedRadius U x) 0 k := by
  rw [saved_node,savedPhysicalNode]
  change p.physicalNode U x k = _
  have h : physicalLabel a k ∉ (p.safe.widths.geom U).deleted x :=
    fun h => hk (mem_filter.mpr ⟨mem_univ _,h⟩)
  by_cases l : k.val < topDim a + 1
  · let b : Fin (topDim a+1) := ⟨k.val,l⟩
    have eq : k = Spin.left (rank_eq a) b := rfl
    rw [eq,physicalLabel_left] at h
    have h' : Fin.cast (dim_top a) b ∈ (p.safe.widths.geom U).frameI x :=
      mem_compl.mpr fun hv => h (mem_filter.mp hv).2
    rw [eq,physicalLabel_left,physicalNode_left,p.frame_retained U x _ h']
    rfl
  · let b : Fin (tail a) := ⟨k.val - (topDim a+1),by have := rank_eq a; omega⟩
    have eq : k = Spin.right (rank_eq a) b := Fin.ext (Nat.add_sub_of_le (le_of_not_gt l)).symm
    rw [eq,physicalLabel_right] at h
    rw [eq,physicalLabel_right,physicalNode_right,p.later_retained U x _ h]
    rfl

theorem residual_sparse :
    let ρ := p.physicalRadius U x
    let y := p.physicalAngle U x
    p.residualCost U x =
      Pairs.remainder ρ (p.savedRadius U x) y 0 f (standard a.M)
        (p.deletedPositions U x) (p.selected U x) := by
  rw [residual_congr]
  exact Pairs.remainder_exact _ _ _ _ _ _ a.rank_pos _ (p.physical_kept U x) _
    (crossPairs_oriented _ _)

theorem trace_cross_sparse (reg : Sweep.Regular (index a.u) a.M f) :
    let ρ := p.physicalRadius U x
    let σ := p.savedRadius U x
    let y := p.physicalAngle U x
    let P := p.selected U x
    let K := standard a.M
    Bands.tracePart ρ y f K * (∏ e ∈ P, p.crossFactor U x e) ≤
      (∏ e ∈ P, p.radialFactor U x e) *
       exp (Pairs.remainder ρ σ y 0 f K (p.deletedPositions U x) P / 2 -
         ∑ e ∈ P, p.angularGain U x e) *
      Bands.tracePart σ (0 : T (WindowLaw.rank a.row)) f K := by
  intro ρ σ y P K
  have h := p.trace_cross_product U x reg
  rw [residual_sparse, ← saved_trace_actual] at h
  exact h

#print axioms physical_kept
#print axioms residual_sparse
#print axioms trace_cross_sparse
#print axioms incident_exact
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
