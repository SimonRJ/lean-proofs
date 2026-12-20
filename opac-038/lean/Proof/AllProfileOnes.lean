import FixedPointLimit

/-! Singletons can be removed after conditioning. This works with any
other family of exceptional sets of asymptotic density zero. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Limit
open Singletons WindowLaw

def plusOnes (bad : ℕ → P → Bool) (n : ℕ) (f : P) : Bool :=
  bad n f || !atLeast 1 f

private theorem count_join (b : P → Bool) (xs : List P) :
    (xs.filter (fun f => b f || !atLeast 1 f)).length +
      (xs.filter (atLeast 1)).length ≤ (xs.filter b).length + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hb : b x <;> cases h : atLeast 1 x <;>
      simp only [List.filter_cons,hb,h,Bool.not_true,Bool.not_false,
        Bool.or_true,Bool.or_false,if_true,Bool.false_eq_true,if_false,List.length_cons] <;>
      omega

theorem plusOnes_rare (bad : ℕ → P → Bool) (hb : Tendsto (badShare bad) atTop (𝓝 0)) :
    Tendsto (badShare (plusOnes bad)) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => ((1:ℕ):ℝ)/√n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow_sqrt
  have b := partition_ratio (j:=fun _ => 1) a
  rw [mul_zero,neg_zero,exp_zero] at b
  have top := (hb.add (tendsto_const_nhds (x:=(1:ℝ)))).sub b
  rw [zero_add,sub_self] at top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
  · filter_upwards with n
    unfold badShare pct; positivity
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := count_join (bad n) (columns n)
    rw [atLeast_count n 1 hn hn] at h
    change badShare (plusOnes bad) n ≤ badShare bad n + 1 - (p (n-1):ℝ)/p n
    unfold badShare pct
    rw [le_sub_iff_add_le, ← add_div,
      show ∀ t : ℝ, t / p n + 1 = (t+p n)/p n by
        intro t;rw [add_div,div_self (positive_p n).ne']]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem add_singletons (bad : ℕ → P → Bool) (hb : Tendsto (badShare bad) atTop (𝓝 0)) :
    ∃ bad' : ℕ → P → Bool, Tendsto (badShare bad') atTop (𝓝 0) ∧
      ∀ n f, bad' n f = false → 1 ≤ f 1 ∧ bad n f = false := by
  refine ⟨plusOnes bad,plusOnes_rare bad hb,?_⟩
  intro n f h
  simp [plusOnes,atLeast] at h
  exact ⟨h.2,h.1⟩

#print axioms plusOnes_rare
#print axioms add_singletons
end OPAC038.Limit
