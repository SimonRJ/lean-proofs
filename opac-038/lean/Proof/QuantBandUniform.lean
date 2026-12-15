import QuantFrameFar
import QuantSevereEnergy
import QuantBandSaving
import QuantAngularSparse

/-! Simultaneous high and low trace estimate. No assumptions on the
chosen pivot, exceptional sets, angular links, or frame remain. The
sparse low-frequency remainder is displayed without a sign claim. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

variable {R : ℝ}

theorem band_uniform (R : ℝ) (hR : 10^15 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ p : PreparedColumn a f R,
      ∀ U : Fields a R, let g := p.safe.widths.geom U
      ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
        p.bandActual U x ≤
          exp (-(10^9)*Iterated.price (a:=a) (g.deleted x) +
            (p.residualCost U x - p.gain U x)/2) * p.bandReference U x := by
  obtain ⟨m,H⟩ := frame_high_actual_far R hR
  obtain ⟨n,G⟩ := Severe.physical_gain R hR
  refine ⟨m+n,?_⟩
  intro b hm g hg reg p U
  filter_upwards [(p.safe.widths.geom U).ae_frameRegular] with x hx
  exact fun he => p.band_suppression U x hR reg he
    (H b (by omega) g hg reg p U x hx) (G b (by omega) g hg reg p U x)

/-- A solution of the transport equation and the estimate on that
very solution. The rank bound follows from the fitted row. -/
theorem fitted_displacement (R : ℝ) (hR : 10^15 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → Numerical a f R ∧
      ∃ (p : PreparedColumn a f R) (s : Solution a f R),
        let g := s.geometry p.safe.widths
        ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
          p.bandActual s.U x ≤
            exp (-(10^9)*Iterated.price (a:=a) (g.deleted x) +
              (p.residualCost s.U x - p.gain s.U x)/2) * p.bandReference s.U x := by
  obtain ⟨m,H⟩ := band_uniform R hR
  obtain ⟨n,G⟩ := displacement_uniform R (by linarith)
  refine ⟨m+n,?_⟩
  intro b hm g hg reg
  obtain ⟨p,d,⟨s⟩⟩ := G b (by omega) (Bands.sharp_rank b) g hg reg
  exact ⟨d,p,s,H b (by omega) g hg reg p s.U⟩

#print axioms band_uniform
#print axioms fitted_displacement
end OPAC038.Torus.Iterated.Fitted.Outside

