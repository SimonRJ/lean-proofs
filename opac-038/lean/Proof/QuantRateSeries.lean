import QuantRateAction

/-! The fitted stationary field gives a central series jet with the
physical reference scalar, uniformly in the column and solution. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open Spin.QuantLog Spin.Empirical
variable {R C : ℝ}

def normalization (f : ℕ → ℕ) (U : Fields a R) : ℝ :=
  ExteriorProduct.pref a f * exp (Formula.referenceAction f U).re

theorem CentralRates.mono {s : Solution a f R} {w : Widths a f R}
    (r : CentralRates s w C) {D : ℝ} (le : C ≤ D) : CentralRates s w D := by
  have e := mul_le_mul_of_nonneg_right le (sq_nonneg (step a.M))
  exact ⟨fun base z hz => (r.top base z hz).mono w.one e,
    fun base i hi x => (r.later base i hi x).mono w.one
      (mul_le_mul_of_nonneg_right le (step_range a).1.le),
    r.rate.trans e,r.pair,fun z hz k => (r.deriv z hz k).trans
      (div_le_div_of_nonneg_right e (by norm_num))⟩

def Solution.series (s : Solution a f R) (p : PreparedColumn a f R)
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (b : Controls a f R) (d : (fittedSource a f).Domain (1000*R))
    (r : CentralRates s p.safe.widths C) :
    Spin.SeriesJet f (s.geometry p.safe.widths).D C R (topTurns a f) (s.geometry p.safe.widths).scales where
  H := centredH f s.U (Formula.referenceAction f s.U)
  pref := ExteriorProduct.pref a f
  positive := ExteriorProduct.pref_pos p.safe.widths
  width := p.safe.widths.one
  cont i _ := (centred_cont p.safe.widths.large s.U (Formula.referenceAction f s.U) p d i).continuousOn
  reflect := centred_reflects p.safe.widths.large s.U s.symmetry p (Formula.referenceAction_real p s)
  top := r.top _
  later i hi x _ := r.later _ i hi x
  K := 2*step a.M^2/(blocks a:ℝ)
  nn := by positivity
  rate := r.rate
  pair z _ := r.pair _ z
  formula z hz := ⟨topDerivs s.U z,r.deriv z hz,Formula.central_formula p s hf reg b d z hz⟩

theorem Solution.series_scalar (s : Solution a f R) (p : PreparedColumn a f R)
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (b : Controls a f R) (d : (fittedSource a f).Domain (1000*R))
    (r : CentralRates s p.safe.widths C) :
    (s.series p hf reg b d r).scalar = normalization f s.U := by
  change ExteriorProduct.pref a f * exp (centredH f s.U (Formula.referenceAction f s.U) ∅ 0).re = _
  rw [centred_empty]
  rfl

theorem central_series_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (p : PreparedColumn a f R) (s : Solution a f R),
        ∀ D : ℝ, C ≤ D →
        let g := s.geometry p.safe.widths
        ∃ j : Spin.SeriesJet f g.D D R (topTurns a f) g.scales,
          j.scalar = normalization f s.U := by
  obtain ⟨L,hL,m,H⟩ := central_rates R hR
  obtain ⟨n,G⟩ := controls_uniform R hR
  obtain ⟨t,T⟩ := fitted_domain (1000*R) (by linarith)
  refine ⟨L,hL,m+n+t,?_⟩
  intro b hm g hg reg p s D le
  have r := (H b (by omega) g hg reg s p.safe.widths).mono le
  have c := G b (by omega) g hg reg p
  have d := T b (by omega) (Bands.sharp_rank b) g hg reg
  exact ⟨s.series p hg reg c d r,s.series_scalar p hg reg c d r⟩

#print axioms Solution.series
#print axioms Solution.series_scalar
#print axioms central_series_uniform
end OPAC038.Torus.Iterated.Fitted.Outside

