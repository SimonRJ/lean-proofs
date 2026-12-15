import QuantLogLater
import QuantMixedDirect

/-! The off-diagonal terms from the logarithms of the power sums.
The uniform estimate applies to all masks and all empirical blocks;
there is no additional active-set hypothesis on z. -/
noncomputable section
open MeasureTheory Finset Metric Real
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Compact.Powers Compact.Slice Outside.FittedReference Coupled
open Outside (Fields fittedSource PreparedColumn)
open Tilt Tilt.Sweep Tilt.Growth WindowLaw

variable {a : Sample} {κ : Type} {R r : ℝ} {S : κ → ℂ} {F : Block a → κ → ℂ → ℂ}

theorem mixed_coeff_le (hr : 0 < r) (safe : Safe R r S F)
    (I : Finset (Block a)) (z : Product a) {i j : Block a}
    (hne : i ≠ j) (hi : i ∉ I) (hj : j ∉ I) (p : κ) :
    ‖mixedCoeff (traceAt R S F I z p) (drift R i (z i) (F i p))
      (drift R j (z j) (F j p))‖ ≤ 1/r^2 := by
  have hij : i ∉ insert j I := by simp [hne,hi]
  have b := safe (insert i I) z p
  have c := safe (insert j I) z p
  have d := safe (insert i (insert j I)) z p
  rw [trace_insert hi] at b
  rw [trace_insert hj] at c
  rw [trace_insert hij,trace_insert hj] at d
  exact mixedCoeff_bound hr (safe I z p) b c d

theorem mixed_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (U : Fields a R) (z : Product a) (i j : Block a) (I : Finset (Block a)),
        i ≠ j → i ∉ I → j ∉ I →
        Paired R (step a.M^2 / (blocks a:ℝ)) i j (z i) (z j)
          (Rectangle.inc (masked (fittedH f U) z) i (insert j I) -
           Rectangle.inc (masked (fittedH f U) z) i I) := by
  obtain ⟨m,hm⟩ := Outside.prepared_uniform R hR
  obtain ⟨n,hn⟩ := Outside.fitted_mixed_direct R hR
  have h1 : 1 ≤ R := by linarith
  have hr : (0:ℝ) < 99/100 := by norm_num
  refine ⟨m+n,?_⟩
  intro a h bd f hf reg U z i j I hne hi hj
  have safe := fitted_safe h1 U (hm a (by omega) bd f hf reg)
  refine ⟨mixedKernel R (count a f) (baseTrace f U) (amp f U) I z i j,
    ⟨sep_analytic h1 U i j _,?_⟩,
    mixed_pairing h1 hr safe (amp_cont h1 U) _ z hne hi hj⟩
  intro y hy
  exact hn a (by omega) bd f hf reg _
    (fun p => (mixed_coeff_le hr safe I z hne hi hj p).trans (by norm_num))
    i _ (node_small h1 U i hy.1) j _ (node_small h1 U j hy.2) hne

#print axioms mixed_uniform
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
