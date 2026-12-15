import Standard

namespace OPAC038.Standard
open Character Singletons Reduction

private theorem complementary (n : Nat) (hn : 2 ≤ n) (xs : List (Nat → Nat))
    (h : ∀ f ∈ xs, Profile n f) :
    (xs.filter (negative n [n-1,1])).length + (xs.filter (atLeast 1)).length =
      xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := standard_neg n hn a (h a (by simp))
    have hi := ih (fun f hf => h f (by simp [hf]))
    by_cases hz : a 1 = 0
    · have he := ha.mpr hz
      have he' : atLeast 1 a = false := by simp [atLeast,hz]
      simp only [List.filter_cons, he, he', if_true, Bool.false_eq_true, if_false,
        List.length_cons]
      omega
    · have he : negative n [n-1,1] a = false := by
        cases hh : negative n [n-1,1] a
        · rfl
        · exact False.elim (hz (ha.mp hh))
      have he' : atLeast 1 a = true := decide_eq_true (show 1 ≤ a 1 by omega)
      simp only [List.filter_cons, he, he', if_true, Bool.false_eq_true, if_false,
        List.length_cons]
      omega

/-- The number of negative standard-character entries is p(n) - p(n-1). -/
theorem standard_count (n : Nat) (hn : 2 ≤ n) :
    negCount n [n-1,1] + p (n-1) = p n := by
  have h := complementary n hn (columns n) (fun f hf => (mem_columns n f).mp hf)
  rw [atLeast_count n 1 (by omega) (by omega)] at h
  exact h

/-- Additional kernel computations, independent of any external data file. -/
theorem degree_four :
    signCount 4 = 2 ∧ negCount 4 [3,1] = 2 ∧ negCount 4 [2,2] = 1 := by
  decide

theorem example_in_paper :
    value 5 [2,2,1] (fun i => if i = 1 ∨ i = 4 then 1 else 0) = 1 := by
  decide

end OPAC038.Standard
