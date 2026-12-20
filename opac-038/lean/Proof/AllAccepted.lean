import AllFamilyCore
import AllProbability

/-! Simultaneous concentration after conditioning on a prescribed degree.
The grid may depend on n. The exception predicate uses no sign data. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree
open Singletons
variable {N L n : ℕ}

open Limit
variable {ι : ℕ → Type} [∀ n, Fintype (ι n)]

def exceptions (a : ∀ n : ℕ, ι n → Fin n → ℝ) :=
  plusOnes (fun n => fails (lengthScale n) (family (padded (a n))))

theorem good_iff (a : ∀ n : ℕ, ι n → Fin n → ℝ) (n : ℕ) (f : ℕ → ℕ) :
    exceptions a n f = false ↔ 1 ≤ f 1 ∧ passes (lengthScale n) (family (padded (a n))) f := by
  simp [exceptions,plusOnes,atLeast,no_fail,and_comm]

theorem rare (a : ∀ n : ℕ, ι n → Fin n → ℝ)
    (ha : ∀ n j i, |a n j i| ≤ 1/2) :
    Tendsto (badShare (exceptions a)) atTop (𝓝 0) := by
  apply plusOnes_rare
  apply rare_of_weighted
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact padded_bound 4097 (a n) (ha n) (length_positive hn)

#print axioms good_iff
#print axioms rare
end OPAC038.Tilt.ExactDegree
