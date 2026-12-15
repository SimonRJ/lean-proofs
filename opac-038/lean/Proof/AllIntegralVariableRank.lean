import AllIntegralVariableSeed

/-! The rank bound follows from the final rounding step of the row construction. -/
noncomputable section
open Real
namespace OPAC038
open Tilt Tilt.Growth Tilt.Sweep Tilt.Layout WindowLaw Reduction

namespace VariableRank
variable {P M : ℕ} {t : List ℕ}

private theorem last_jump {b : ℕ} (sp : 0 < Growth.step M)
    (lo : 25*P^2 < 16*M) (round : (b:ℝ)-1 < Growth.step M * P) :
    (↑(P+b):ℝ) ≤ (1+Growth.step M)*(4/5*√(M:ℝ)) + 1 := by
  have a : (P:ℝ) ≤ 4/5*√(M:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [show 25*(P:ℝ)^2 < 16*M by exact_mod_cast lo]
  rw [Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left a sp.le,a,round]

private theorem tail_bound (sp : 0 < Growth.step M) (g : Growth.Tail M P t)
    (hi : (P:ℝ) ≤ (1+Growth.step M)*(4/5*√(M:ℝ))+1) :
    (↑(P+t.sum):ℝ) ≤ (1+Growth.step M)*(4/5*√(M:ℝ))+1 := by
  induction g with
  | stop p _ => simpa using hi
  | more p t pre rest ih =>
    rw [List.sum_cons,← Nat.add_assoc]
    exact ih (last_jump sp pre (by
      linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ Growth.step M*p)]))


theorem plan_bound (σ : Tilt.ScaleData) {u n M : ℕ} {L : List ℕ}
    (h : Tilt.Saddle.threshold ≤ u) (d : Tilt.Flex.Sampling σ (index u) n M)
    (g : Growth.Recipe M L) (Y : Growth.Heights M L) {x y : ℕ}
    (b : Tilt.Layout.Built n (plan g Y) x y) :
    (rank ((plan g Y).row x y):ℝ) ≤ (1+Growth.step M)*(4/5*√(M:ℝ))+1 := by
  have sp := (Adapt.Tilt.Growth.step_small σ (Saddle.initial h) d).1
  have lo := (Adapt.Tilt.Growth.first_bounds σ (Saddle.initial h) d).2.2
  have odd := odd_bounds (show 0 < Growth.step M * ↑(2^firstIndex M : ℕ) by positivity)
  have eq : rank ((plan g Y).row x y) = 2^firstIndex M+second M+L.sum := by
    rw [← b.len]
    change (2^firstIndex M :: second M :: Tilt.Layout.counts Y.rest).sum = _
    rw [Y.shape,List.sum_cons,List.sum_cons,← Nat.add_assoc]
  rw [eq]
  exact tail_bound sp g.follows (last_jump sp lo odd.2.1)

#print axioms plan_bound
end VariableRank
end OPAC038
