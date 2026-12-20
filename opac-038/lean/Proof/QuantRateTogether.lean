import QuantRateSavedEstimate
import QuantVerified

/-! One threshold, one constant, and one normalization for the central
and padded calculations. Only suppression of the original product
relative to the modified product is used as an exterior input. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open ExteriorProduct
variable {R C : ℝ}

def Common (p : PreparedColumn a f R) (s : Solution a f R) (C : ℝ) : Prop :=
  let g := s.geometry p.safe.widths
  (∃ j : Spin.SeriesJet f g.D C R (topTurns a f) g.scales,
    j.scalar = normalization f s.U) ∧
    ∀ x : Circles a, s.expanded p.safe.widths x C

theorem common_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (p : PreparedColumn a f R) (s : Solution a f R),
        ∀ D : ℝ, C ≤ D → Common p s D := by
  obtain ⟨L,hL,m,H⟩ := central_series_uniform R hR
  obtain ⟨K,_,n,G⟩ := expansion_uniform R hR
  refine ⟨max L K,hL.trans_le (le_max_left _ _),m+n,?_⟩
  intro b hm g hg reg p s D le
  exact ⟨H b (by omega) g hg reg p s D ((le_max_left _ _).trans le),
    G b (by omega) g hg reg p s D ((le_max_right _ _).trans le)⟩

theorem cofinal_series (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ b q : ℕ, ∃ a : Sample, b ≤ a.n ∧ q ≤ a.u ∧
      Small a (chargeConstant C) ∧ 534*Singletons.p a.n ≤ 1000*a.profiles.length ∧
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        Numerical a f R ∧ ∃ (p : PreparedColumn a f R) (s : Solution a f R),
        let g := s.geometry p.safe.widths
        g.Floors ∧ g.D.Small ∧ Tied g.D g.scales ∧ Common p s C ∧
        (∃ pieces : Pieces a, Slices f g.D C g.L g.t (normalization f s.U) g.scales pieces) ∧
        ∀ x : Circles a, ‖modified s p.safe.widths x‖ ≤
          exp ((3/50)*Iterated.price (a:=a) (g.deleted x)) *
            (normalization f s.U * g.paddedProduct x) := by
  obtain ⟨m₀,N₀⟩ := displacement_uniform R hR
  obtain ⟨C,hc,m₁,H⟩ := common_uniform R hR
  refine ⟨C,hc,?_⟩
  intro b q
  let m := m₀+m₁
  obtain ⟨a,hn,hu,_,mass,sm,bd⟩ :=
    calibrated_samples (chargeConstant C) (charge_pos hc) (max b (m*m+m+1)) q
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
  have u := H a (by omega) f hf reg p s C le_rfl
  obtain ⟨j,hj⟩ := u.1
  refine ⟨d,p,s,l,sd,t,u,⟨j.pieces,?_⟩,fun x =>
    s.modified_le p.safe.widths x p hc sm (u.2 x)⟩
  rw [← hj]
  exact j.slices hc sm

def UniformSuppression (R : ℝ) : Prop :=
  ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
    Sweep.Regular (index a.u) a.M f → ∀ (p : PreparedColumn a f R) (s : Solution a f R),
      s.suppression p.safe.widths

theorem uniform_of_suppression (hR : 10^6 ≤ R) (h : UniformSuppression R) : UniformContour := by
  obtain ⟨m,H⟩ := h
  obtain ⟨n,G⟩ := displacement_uniform R hR
  obtain ⟨K,hK,k,A⟩ := common_uniform R hR
  refine ⟨K,hK,m+n+k,?_⟩
  intro b hm sm bd g hg reg
  obtain ⟨p,_,⟨s⟩⟩ := G b (by omega) bd g hg reg
  obtain ⟨⟨j,hj⟩,e⟩ := A b (by omega) g hg reg p s K le_rfl
  apply s.witnesses p.safe.widths hK sm j
  rw [hj]
  exact s.exterior_of_suppression p.safe.widths p e (H b (by omega) g hg reg p s)

theorem winning_of_suppression (hR : 10^6 ≤ R) (h : UniformSuppression R) :
    (∀ b : ℕ, ∃ n ≥ b, OPAC038.Schur.Winning n) ∧ ¬Reduction.EventualMaximum :=
  winning_of_uniform (uniform_of_suppression hR h)

#print axioms common_uniform
#print axioms cofinal_series
#print axioms uniform_of_suppression
#check @winning_of_suppression
#print axioms winning_of_suppression
end OPAC038.Torus.Iterated.Fitted.Outside

