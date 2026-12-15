import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity

/-! Select one row per degree with an error tending to zero.
No monotonicity of the property in the error parameter is necessary. -/
open Filter Topology
namespace OPAC038.Tilt.ExactDegree

theorem choose_rows (P : ℕ → ℝ → List ℕ → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ row, P n ε row) :
    ∃ e : ℕ → ℝ, ∃ row : ℕ → List ℕ, Tendsto e atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < e n ∧ P n (e n) (row n)) := by
  classical
  let err (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have pos (j : ℕ) : 0 < err j := by unfold err; positivity
  let good (n j : ℕ) := ∃ row, P n (err j) row
  let k (n : ℕ) := Nat.findGreatest (good n) n
  have grows : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop j, h (err j) (pos j)] with n hj hn
    exact Nat.le_findGreatest (P := good n) hj hn
  let row (n : ℕ) : List ℕ := if q : good n (k n) then Classical.choose q else []
  have shrinks : Tendsto err atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨err ∘ k, row, shrinks.comp grows, ?_⟩
  filter_upwards [h (err 0) (pos 0)] with n hn
  have q : good n (k n) := Nat.findGreatest_spec (P := good n) (Nat.zero_le n) hn
  refine ⟨pos (k n), ?_⟩
  rw [show row n = Classical.choose q from dif_pos q]
  exact Classical.choose_spec q

#print axioms choose_rows
end OPAC038.Tilt.ExactDegree
