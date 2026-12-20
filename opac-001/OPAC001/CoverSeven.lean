/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# The `m = 7` rule is complete for `n = 7k + 5 ≤ 33`

See `CoverSevenA` for the method. This covers finitely many `n` only; OPAC-001 remains open.
-/
import OPAC001.CoverSevenB
import OPAC001.CoverSevenC

namespace OPAC001
namespace InertSeven

/-- **Complete for `n = 7k + 5 ≤ 33`.** The combined rule moves every partition of `n`. -/
theorem casc7_total (k : ℕ) (hk : k ≤ 4) (p : Nat.Partition (7 * k + 5)) : (casc7 k).dom p := by
  apply dom_of_covL
  have hm := sortedParts_mem_gen p
  interval_cases k
  · exact cov5 _ hm
  · exact cov12 _ hm
  · exact cov19 _ hm
  · exact cov26 _ hm
  · exact cov33 _ hm

end InertSeven

end OPAC001
