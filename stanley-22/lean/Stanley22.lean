import Count
import Schur

/-! A four-variable obstruction to Schur positivity. The graph is the
    counterexample of Prajapati and independently Matherne and Morales.
    No claim about minimality or other claw-free graphs is needed. -/
namespace Stanley22

/-- The exponents of the colouring monomial in colour order 0,1,2,3. -/
def exponents : Assignment → Exp4
  | [] => (0,0,0,0)
  | (_,k) :: f =>
    let (a,b,c,d) := exponents f
    match k.val with
    | 0 => (a+1,b,c,d)
    | 1 => (a,b+1,c,d)
    | 2 => (a,b,c+1,d)
    | _ => (a,b,c,d+1)

/-- The coefficient of x^target in the four-colour chromatic symmetric
    polynomial times det(xᵢ^(4−j)). Each proper colouring contributes once,
    by mem_colourings and colourings_nodup. -/
def alternated (A : Adj) (vs : List Vertex) (target : Exp4) : Int :=
  ((colourings A vs).map fun f => shifted (exponents f) target).sum

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000

theorem negative_coefficient : alternated line vertices goal = -64 := by
  decide +kernel

theorem counterexample :
    ∃ (vs : List Vertex) (A : Adj), vs.length = 12 ∧ vs.Nodup ∧
    Simple A ∧ ClawFree A vs ∧ ¬ Positive (alternated A vs) := by
  refine ⟨vertices, line, rfl, vertices_distinct, line_simple, line_claw_free vertices, ?_⟩
  intro h
  have hnonneg := obstruction _ h
  rw [negative_coefficient] at hnonneg
  exact (by decide : ¬ (0 : Int) ≤ -64) hnonneg

#print axioms mem_colourings
#print axioms colourings_nodup
#print axioms negative_coefficient
#print axioms counterexample
end Stanley22
