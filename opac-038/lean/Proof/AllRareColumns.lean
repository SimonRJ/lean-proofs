import AllRareSample
import AllSubsequence
import AllProfileOnes

/-! Excluding partitions without a singleton still loses a vanishing
fraction, even along the diagonally selected sequence of samples. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Limit
open Singletons WindowLaw Tilt Tilt.Sweep

private theorem add_loss (b : P → Bool) (xs : List P) :
    (xs.filter (fun f => b f || !atLeast 1 f)).length +
      (xs.filter (atLeast 1)).length ≤ (xs.filter b).length + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hb : b x <;> cases h : atLeast 1 x <;>
      simp only [List.filter_cons,hb,h,Bool.not_true,Bool.not_false,
        Bool.or_true,Bool.or_false,if_true,Bool.false_eq_true,if_false,List.length_cons] <;>
      omega

theorem missed_ones {N : ℕ → ℕ} {bad : ℕ → P → Bool} (hN : Tendsto N atTop atTop)
    (hb : Tendsto (missed N bad) atTop (𝓝 0)) :
    Tendsto (missed N (plusOnes bad)) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => ((1:ℕ):ℝ)/√n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow_sqrt
  have b := partition_ratio (j:=fun _ => 1) a
  rw [mul_zero,neg_zero,exp_zero] at b
  have top := (hb.add (tendsto_const_nhds (x:=(1:ℝ)))).sub (b.comp hN)
  rw [zero_add,sub_self] at top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
  · filter_upwards with k
    unfold missed pct; positivity
  · filter_upwards [hN.eventually (eventually_gt_atTop (0:ℕ))] with k hk
    have h := add_loss (bad k) (columns (N k))
    rw [atLeast_count (N k) 1 hk hk] at h
    change missed N (plusOnes bad) k ≤ missed N bad k + 1 - (p (N k-1):ℝ)/p (N k)
    unfold missed pct
    rw [le_sub_iff_add_le, ← add_div,
      show ∀ t : ℝ, t / p (N k) + 1 = (t+p (N k))/p (N k) by
        intro t;rw [add_div,div_self (positive_p (N k)).ne']]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem full_rare_sequence (m q : ℕ → ℕ) :
    ∃ a : ℕ → Shift.Sample,
      StrictMono (fun k => (a k).n) ∧
      (∀ k, m k ≤ (a k).M ∧ q k ≤ (a k).u) ∧
      ∃ bad : ℕ → P → Bool,
        Tendsto (missed (fun k => (a k).n) bad) atTop (𝓝 0) ∧
        ∀ k f, bad k f = false → 1 ≤ f 1 ∧ reject (index (a k).u) f = false := by
  obtain ⟨a,inc,ok,hN,_,_,b⟩ := rare_sequence m q
  let bad := fun k => reject (index (a k).u)
  refine ⟨a,inc,ok,plusOnes bad,missed_ones hN b,?_⟩
  intro k f hf
  simp [plusOnes,atLeast,bad] at hf
  exact ⟨hf.2,hf.1⟩

#print axioms missed_ones
#print axioms full_rare_sequence
end OPAC038.Limit
