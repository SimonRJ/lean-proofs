import NoOnes
import Calibration

namespace OPAC038

open Singletons Reduction

/-- The standard row has zero limiting density of negative entries in
the coefficient model. The formulation contains no limit library. -/
theorem standard_density_zero (k : Nat) (hk : 0 < k) :
    ∃ B, ∀ n, B ≤ n → k * negCount n [n-1,1] ≤ p n := by
  obtain ⟨B, hB⟩ := NoOnes.eventual k hk
  refine ⟨B+2, ?_⟩
  intro n hn
  have hu := hB n (by omega)
  have eq := congrArg (fun v => k*v) (Standard.standard_count n (by omega))
  dsimp only at eq
  rw [Nat.mul_add] at eq
  omega

/-- An effective obstruction to eventual maximality. At arbitrarily
large indices it suffices for the sum of the long partition tail and
the explicitly defined missed comparisons to be at most 49.9 percent.
There is no assumption about the asymptotics of p(n-1)/p(n). -/
theorem joint_budget
    (witness : ∀ B : Nat, ∃ M, B ≤ M ∧ ∃ c : Candidate M,
      1000 * (p (size c-(cut M+1)) + loss c) ≤ 499 * p (size c)) :
    ¬ EventualMaximum := by
  obtain ⟨B, hB⟩ := NoOnes.eventual 1000 (by decide)
  rintro ⟨n₀, hmax⟩
  obtain ⟨M, hM, c, budget⟩ := witness (B+n₀+3)
  have big : M ≤ size c := c.large
  have one := hB (size c) (by omega)
  have hd : cut M < size c := by unfold cut; omega
  have better : signCount (size c) < negCount (size c) c.row := by
    apply beats_sign (size c) (cut M) c.row (by omega) hd c.last
    unfold loss at budget
    omega
  exact Nat.not_lt_of_le (hmax (size c) (by omega) c.row c.valid) better

/-- Cofinal violation allowing 34 failures per thousand columns when the
partition tail accounts for at most 465 per thousand. -/
theorem robust_disproof
    (witness : ∀ B : Nat, ∃ M, B ≤ M ∧ ∃ c : Candidate M,
      1000 * p (size c-(cut M+1)) ≤ 465 * p (size c) ∧
      1000 * loss c ≤ 34 * p (size c)) :
    ¬ EventualMaximum := by
  apply joint_budget
  intro B
  obtain ⟨M, hm, c, h1, h2⟩ := witness B
  refine ⟨M, hm, c, ?_⟩
  omega

/-- A pairing of the two remaining analytic inputs for a specified family.
The statement is a definition, not a proof of the estimates. -/
def TwoEstimates (c : ∀ M, Candidate M) (a b : Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ B, ∀ M, B ≤ M →
    let n := size (c M)
    k * (b * p (n-(cut M+1))) ≤ k * (a * p n) + b * p n ∧
    k * loss (c M) ≤ p n

theorem inputs_of_two (c : ∀ M, Candidate M) (a b : Nat) (h : TwoEstimates c a b) :
    Inputs c a b := by
  intro k hk
  obtain ⟨B, hB⟩ := NoOnes.eventual k hk
  obtain ⟨D, hD⟩ := h k hk
  refine ⟨B+D, ?_⟩
  intro M hM
  have hsize : M ≤ size (c M) := (c M).large
  exact ⟨hB (size (c M)) (by omega), hD M (by omega)⟩

/-- For b positive, each rational upper cut a/b on the tail produces
a lower cut 1-a/b on the row proportion, provided the loss is negligible. -/
theorem lower_cut (c : ∀ M, Candidate M) (a b : Nat) (h : TwoEstimates c a b)
    (k : Nat) (hk : 0 < k) :
    ∃ B, ∀ M, B ≤ M →
      let P := p (size (c M))
      k * (b * P) ≤ k * (b * count (c M)) + k * (a * P) + 3 * (b * P) :=
  lower_bound c a b (inputs_of_two c a b h) k hk

/-- The two asymptotic estimates are still hypotheses.
The cofinal criterion 'joint_budget' is an alternative requiring less. -/
theorem disproof_of_estimates (c : ∀ M, Candidate M) (h : TwoEstimates c 464 1000) :
    ¬ EventualMaximum := conditional_disproof c (inputs_of_two c 464 1000 h)

end OPAC038
