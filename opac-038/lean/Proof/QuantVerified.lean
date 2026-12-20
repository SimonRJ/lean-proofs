import QuantCentral
import QuantLogIdentity
import QuantAngularCost
import QuantFrameWall

/-! Unconditional conclusions for a single fitted row at arbitrarily large
degrees. The same solution on each regular column is used in the central
power series and in the exterior estimate. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open Spin.Empirical Spin.QuantLog
open scoped ComplexConjugate
variable {R : ℝ}

theorem numerical (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → Numerical a f R := by
  obtain ⟨m,h⟩ := numerical_uniform R hR
  exact ⟨m,fun b hb => h b hb (Bands.sharp_rank b)⟩

def CentralPowers (p : PreparedColumn a f R) (s : Solution a f R) : Prop :=
  let H := fittedH f s.U
  let g := s.geometry p.safe.widths
  (∀ I, Continuous (H I)) ∧
  (∀ I z, H I (-z) = conj (H I z)) ∧
  (∀ z, active g.D R g.t z →
    Represented R (2*(40*R*step a.M + ‖s.U.u (first a)‖)^2)
      (first a) (first a) (z (first a)) (z (first a))
      (H {first a} (single (first a) (z (first a))) - H ∅ 0)) ∧
  (∀ i, i ≠ first a → ∀ x : Coord a i,
    Represented R (20000*(40*R+1)^2 * step a.M) i i x x (H {i} (single i x) - H ∅ 0)) ∧
  (∀ (z : Product a) (i j : Empirical.Block a) (I : Finset (Empirical.Block a)),
    i ≠ j → i ∉ I → j ∉ I →
    Represented R (step a.M^2 / (blocks a:ℝ)) i j (z i) (z j)
      (Rectangle.inc (masked H z) i (insert j I) - Rectangle.inc (masked H z) i I))

theorem cofinal_displacement (R C : ℝ) (hR : 10^15 ≤ R) (hC : 0 < C) (b q : ℕ) :
    ∃ a : Sample, b ≤ a.n ∧ q ≤ a.u ∧ Small a (chargeConstant C) ∧
      534*Singletons.p a.n ≤ 1000*a.profiles.length ∧
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        Numerical a f R ∧ ∃ (p : PreparedColumn a f R) (s : Solution a f R),
          let g := s.geometry p.safe.widths
          g.Floors ∧ g.D.Small ∧ Tied g.D g.scales ∧ CentralPowers p s ∧
          ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
            ‖rawF a f g.D (rank_eq a) (pack a x)‖ * p.paid s.U x ≤
              exp (-(10^9)*Iterated.price (a:=a) (g.deleted x)) *
                (p.adjustedFactors s x * ‖ExteriorProduct.powerTerm s p.safe.widths x‖) := by
  have hR' : 10^6 ≤ R := by linarith
  obtain ⟨m₀,N₀⟩ := displacement_uniform R hR'
  obtain ⟨m₁,H⟩ := central_power_series R hR'
  obtain ⟨m₂,G⟩ := raw_uniform R hR
  let m := m₀+m₁+m₂
  obtain ⟨a,hn,hu,_,mass,sm,bd⟩ :=
    calibrated_samples (chargeConstant C) (charge_pos hC) (max b (m*m+m+1)) q
  have hm : m ≤ a.M := by
    by_contra! bad
    have hs := a.S.toSampling.upperSquare
    have ht := Nat.mul_le_mul bad.le bad.le
    omega
  unfold m at hm
  refine ⟨a,(le_max_left _ _).trans hn,hu,sm,mass,?_⟩
  intro f hf reg
  obtain ⟨p,d,⟨s⟩⟩ := N₀ a (by omega) bd f hf reg
  obtain ⟨l,sd,t⟩ := p.safe.widths.first_three s.U
  exact ⟨d,p,s,l,sd,t,H a (by omega) f hf reg p s,G a (by omega) f hf reg p s⟩

#print axioms numerical
#print axioms cofinal_displacement
end OPAC038.Torus.Iterated.Fitted.Outside

