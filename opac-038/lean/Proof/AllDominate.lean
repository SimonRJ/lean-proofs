import AllDominateTail
import AllRatioUpper

/-! Uniform caps for a profile from the specified degree n. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Singletons Limit
variable {n : ℕ}


theorem spike_rare : Tendsto (badShare spikeBad) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds spikeError_limit
  · filter_upwards with n
    unfold badShare pct
    positivity
  filter_upwards [ratio_upper (1/4) (by norm_num) (by norm_num),eventually_ge_atTop (3:ℕ)]
    with n rat hn
  exact spike_share hn rat

theorem spike_event :
    ∃ bad : ℕ → (ℕ → ℕ) → Bool, Tendsto (badShare bad) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ f, Profile n f → bad n f = false →
        (∀ k : ℕ, (k:ℝ)*f k ≤ 3*lengthScale n*log (n:ℝ)) ∧
        (∀ k : ℕ, k ≤ 4*10^10 → (k:ℝ)*f k ≤ lengthScale n*log (n:ℝ)/10^6) :=
  ⟨spikeBad,spike_rare,Eventually.of_forall (fun _ => spike_ok)⟩

#print axioms spike_rare
#print axioms spike_event
end OPAC038.Tilt.ExactDegree
