import Stanley22

/-! The second witness from Example 2.2 of Matherne and Morales
    (arXiv:2607.21508). This uses their vertex labels for the root graph. -/
namespace Stanley22

def other : List Vertex :=
  [(2,7), (3,6), (4,5), (6,10), (3,10), (8,10),
   (1,8), (7,10), (5,9), (4,9), (7,9), (1,9)]

theorem other_distinct : other.Nodup := by decide +kernel

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000

theorem second_coefficient : alternated line other goal = -40 := by
  decide +kernel

theorem second_counterexample :
    other.length = 12 ∧ other.Nodup ∧ Simple line ∧ ClawFree line other ∧
    ¬ Positive (alternated line other) := by
  refine ⟨rfl, other_distinct, line_simple, line_claw_free other, ?_⟩
  intro h
  have hnonneg := obstruction _ h
  rw [second_coefficient] at hnonneg
  exact (by decide : ¬ (0 : Int) ≤ -40) hnonneg

#print axioms second_coefficient
#print axioms second_counterexample
end Stanley22
