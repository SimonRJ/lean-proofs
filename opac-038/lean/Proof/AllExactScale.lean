import AllExactScaleBase
import AllExactScaleSlack

/-! The polynomial test budget and low-frequency cutoff are admissible
for the integer tilting scale of every sufficiently large degree. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Tilt.ExactDegree
open Limit


theorem scale_bounds {ι : ℕ → Type} [∀ n,Fintype (ι n)] (d : ℕ)
    (size : ∀ᶠ n in atTop, Fintype.card (ι n) ≤ (n+1)^d) :
    ∀ᶠ n : ℕ in atTop, 0 < lengthScale n ∧ lengthScale n ^ 2 ≤ 16*n ∧
    (2+Tilt.slack (ι n) n)^9 ≤ (lengthScale n:ℝ) ∧ 128 * lowEnd n ≤ lengthScale n := by
  filter_upwards [slack_log d size, log_ninth (by positivity : 0 < 64007+4*(d:ℝ)),
      low_bound,eventually_gt_atTop (0 : ℕ)] with n s h l hn
  exact ⟨length_positive hn,length_sq n,
    (pow_le_pow_left₀ (add_nonneg (by norm_num) (slack_nonnegative (ι n) n)) s 9).trans
      (h.trans (length_lower n)),l⟩

#print axioms scale_bounds
end OPAC038.Tilt.ExactDegree
