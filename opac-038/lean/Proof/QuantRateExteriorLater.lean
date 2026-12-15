import QuantRateExteriorGroup

/-! Recover the physical suffix coordinates in the order used by
the remaining edge ratios. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

set_option maxHeartbeats 600000 in
theorem original_later (i : Fin a.tail.length) (v : Fin (laterDim a i)) :
    p.originalList U x i.succ (Fin.cast (suffix_size a i) v) = p.physicalLater U x i v := by
  have e := p.unrotate U x (Spin.right (rank_eq a) ((byBlock a).symm ⟨i,v⟩))
  rw [p.physicalNode_right,physicalLabel_right,lateKey,laterA] at e
  let F := fun k : Key (laterDim a) =>
    p.originalList U x k.1.succ (Fin.cast (suffix_size a k.1) k.2)
  let G := fun k : Key (laterDim a) => p.physicalLater U x k.1 k.2
  have t : F (byBlock a ((byBlock a).symm ⟨i,v⟩)) = G (byBlock a ((byBlock a).symm ⟨i,v⟩)) :=
    mul_left_cancel₀ (p.phase_ne U x) e.symm
  rw [(byBlock a).apply_symm_apply] at t
  exact t

#print axioms original_later
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
