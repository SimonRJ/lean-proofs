import AllTailSize
import AllTailTests

/-! The unmodified joint rejection event has vanishing probability
under the tilt. The estimate holds for every d. -/
noncomputable section
open Finset Real Filter Topology
namespace OPAC038.Tilt.Sweep
open Arc

theorem joint_tail_sharp (d : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Box (width d) => reject d (decode x) = true),
      law (scale d) x ≤ 1/(2000*((d:ℝ)+1)) := by
  have hl : 0 < scale d := by unfold scale;positivity
  have a := (Tail.multiple_tests hl (family (Chord.weights (scale d) (width d)))
    (legal _ Chord.weights_bound)).trans
      (one_div_le_one_div_of_le (by positivity : 0 < 4000*((d:ℝ)+1))
        (mul_le_mul_of_nonneg_left (Tail.coarse d) (by norm_num)))
  have b := (Tail.multiple_tests hl (vector (width d)) vector_bound).trans
      (one_div_le_one_div_of_le (by positivity : 0 < 4000*((d:ℝ)+1))
        (mul_le_mul_of_nonneg_left (Tail.fine d) (by norm_num)))
  refine le_trans ?_ ((add_le_add a b).trans_eq ?_)
  · rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have := law_nonneg hl x
    unfold reject lost
    split_ifs <;> first | linarith | simp_all
  · field_simp
    <;> ring

theorem joint_tail_limit :
    Tendsto (fun d : ℕ =>
      ∑ x ∈ Finset.univ.filter (fun x : Box (width d) => reject d (decode x) = true),
        law (scale d) x) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => 1/(2000*((d:ℝ)+1))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    apply tendsto_atTop.2
    intro b
    have ht : ∀ᶠ d : ℕ in atTop, b ≤ (d:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)
    filter_upwards [ht] with d hd
    linarith only [hd,Nat.cast_nonneg (α:=ℝ) d]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => sum_nonneg (fun _ _ => law_nonneg (by unfold scale; positivity) _))
    joint_tail_sharp

#print axioms joint_tail_sharp
#print axioms joint_tail_limit
end OPAC038.Tilt.Sweep
