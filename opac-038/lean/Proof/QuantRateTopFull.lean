import QuantRateTop
import QuantRateCrossPair
import QuantTopFull

/-! The whole top gradient at the zero field decays quadratically in
the step, uniformly on the large complex disk. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
open MeasureTheory

theorem fitted_gradient_top_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ z : ℂ, ‖z‖ ≤ 40*R →
        ‖(fittedSource a f).gradient (laws a R) (0 : Index a → Disk R) (first a) z‖ ≤
          C * step a.M^2 := by
  obtain ⟨C,cp,m₀,H₀⟩ := top_power_rate R hR
  obtain ⟨m₁,H₁⟩ := fitted_pair_gradient_top R hR
  refine ⟨C+40*R+1/32,by linarith,m₀+m₁,?_⟩
  intro a h bd f hf reg z hz
  let s := fittedSource a f
  let u := (0 : Index a → Disk R)
  let A := ∑ k, s.num k (first a) z / s.P (laws a R) u k
  let B := Complex.I * (topBand a f:ℂ) * (topTau a f:ℂ) * z / (N a:ℂ)^2
  let H := Complex.I * (a.x:ℂ) * (topTau a f:ℂ) * z / (N a:ℂ)
  let J := ∑ j, ∫ y, s.pairKernel (first a) j z (FiniteSource.node u j y) ∂laws a R j
  have pow : ‖A - (B-z^2/2)‖ ≤ C * step a.M^2 := H₀ a (by omega) bd f hf reg z hz
  have hei : ‖B-H‖ ≤ step a.M^2 * (40*R) :=
    (top_height_mismatch hf reg z).trans
      (mul_le_mul (TopKernel.low_scale_rate a) hz (norm_nonneg _) (sq_nonneg _))
  have pai : ‖J‖ ≤ step a.M^2/32 := H₁ a (by omega) bd f hf reg z hz
  have decomp : s.gradient (laws a R) u (first a) z =
       (A-(B-z^2/2)) + (B-H) + J := by
    rw [FiniteSource.gradient,show s.height (first a) = a.x from fitted_height_top a f,
      show s.width (first a) = topTau a f from width_first a f,
      show s.size (first a) = N a from rfl]
    change z^2/2 - H + A + J = _
    ring
  rw [decomp]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add pow hei))
    pai).trans_eq (by ring))

#print axioms fitted_gradient_top_rate
end OPAC038.Torus.Iterated.Fitted.Outside
