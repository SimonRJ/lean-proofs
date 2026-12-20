import FittedDomain
import FittedSolution
import ReferenceMoments
import HighAtWidth
import FittedPairIdentity

/-! The unconditional sample and contour assertions and their exact
interface with the remaining local inequalities. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference

variable {a : Sample} {f : ℕ → ℕ} {R C : ℝ}

/-- All conclusions here use the fitted sample and the actual regular
profile. In particular there is no analytic assumption in the type of
the cofinal construction theorem below. -/
structure PreparedColumn (a : Sample) (f : ℕ → ℕ) (R : ℝ) : Prop where
  safe : Safe a f R
  domain : (fittedSource a f).Domain R
  cost : ∀ k, ∑ j, (fittedSource a f).traceCost R k j ≤ 1/100
  energy : Outlier.energy (index a.u) (standard a.M) f (topTurns a f * R) =
    (N a : ℝ)^2 * R^2

theorem prepared_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f → PreparedColumn a f R := by
  obtain ⟨m₀,H₀⟩ := fitted_safe R hR
  obtain ⟨m₁,H₁⟩ := fitted_domain R hR
  obtain ⟨m₂,H₂⟩ := fitted_trace_cost R (by linarith)
  refine ⟨m₀+m₁+m₂,?_⟩
  intro b h bd p hp reg
  exact ⟨H₀ b (by omega) bd p hp reg,H₁ b (by omega) bd p hp reg,
    H₂ b (by omega) bd p hp reg,top_high_energy hp reg _⟩

theorem PreparedColumn.trace_bound (p : PreparedColumn a f R)
    (u : Index a → Disk R) (bu : ‖u‖ ≤ 1/8) (k : ↥(powers a f)) :
    ‖(fittedSource a f).P (laws a R) u k - 1‖ ≤ 1/100 ∧
      99/100 ≤ ‖(fittedSource a f).P (laws a R) u k‖ := by
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a p.domain.hr
  have b := ((fittedSource a f).trace_bound (laws a R) (support a p.domain.hr) u bu k).trans (p.cost k)
  refine ⟨b,?_⟩
  have z := norm_sub_norm_le (1:ℂ) ((fittedSource a f).P (laws a R) u k)
  rw [norm_one,norm_sub_rev] at z
  linarith only [z,b]

/-- Cofinal geometry with the same order of quantifiers as the target:
the field is free, and a single row works simultaneously for all of its
regular columns. No density inequalities are asserted for the zero field. -/
theorem cofinal_geometry (R C : ℝ) (hR : 10^6 ≤ R) (hC : 0 < C) (b q : ℕ) :
    ∃ a : Sample, b ≤ a.n ∧ q ≤ a.u ∧ Small a (chargeConstant C) ∧
      534*Singletons.p a.n ≤ 1000*a.profiles.length ∧
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        PreparedColumn a f R ∧ Nonempty (Fields a R) ∧
        ∀ U : Fields a R, ∃ g : Geometry a, g.Floors ∧ g.D.Small ∧
          Tied g.D g.scales ∧ g.L = R ∧ g.t = topTurns a f ∧ g.s = laterTurns a widthJ ∧
          (∀ k, g.D.topFn k 0 = 0) ∧
          (∀ k x, |x| ≤ R → g.D.topFn k ((g.t*x:ℝ) : UnitAddCircle) =
            (g.t:ℂ) * Coupled.ext (U.u (first a)) x) ∧
          (∀ (k : Fin (tail a)) (x : ℝ), |x| ≤ R →
            g.D.laterFn k ((g.scales k*x:ℝ) : UnitAddCircle) =
              (g.scales k:ℂ) * Coupled.ext (U.u (byBlock a k).1.succ) x) := by
  obtain ⟨m,H⟩ := prepared_uniform R hR
  obtain ⟨a,hn,hu,_,mass,sm,bd⟩ :=
    calibrated_samples (chargeConstant C) (charge_pos hC) (max b (m*m+m+1)) q
  have hm : m ≤ a.M := by
    by_contra! bad
    have hs := a.S.toSampling.upperSquare
    have ht := Nat.mul_le_mul bad.le bad.le
    omega
  refine ⟨a,(le_max_left _ _).trans hn,hu,sm,mass,?_⟩
  intro p hp reg
  have h := H a hm bd p hp reg
  have w := h.safe.widths
  refine ⟨h,⟨Fields.zero _ _⟩,?_⟩
  intro U
  obtain ⟨l,d,t⟩ := w.first_three U
  exact ⟨w.geom U,l,d,t,rfl,rfl,rfl,w.top_zero U,fun k _ h => w.top_inner U k h,
    fun k _ h => w.later_inner U k h⟩

theorem PreparedColumn.solve (p : PreparedColumn a f R) (n : Numerical a f R) :
    Nonempty (Solution a f R) := p.safe.solution (p.safe.bounds p.domain n)

/-- The two analytic tasks are left as typed inputs, quantified over
actual regular profiles. The second one can use the fixed point, its
affine identity and symmetry, and the geometry already constructed. -/
theorem uniform_of_local (hR : 10^6 ≤ R) (hc : 0 < C) (m : ℕ)
    (bounds : ∀ a : Sample, m ≤ a.M → Small a (chargeConstant C) →
      200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        PreparedColumn a f R → Numerical a f R)
    (density : ∀ a : Sample, m ≤ a.M → Small a (chargeConstant C) →
      200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ p : PreparedColumn a f R, Numerical a f R → ∀ s : Solution a f R,
          let w := p.safe.widths
          ∃ j : Spin.SeriesJet f (s.geometry w).D C R (topTurns a f) (s.geometry w).scales,
            s.Exterior w C j.scalar) :
    UniformContour := by
  obtain ⟨m₀,H⟩ := prepared_uniform R hR
  refine ⟨C,hc,max m m₀,?_⟩
  intro b h sm bd g hp reg
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  have p := H b h₂ bd g hp reg
  have n := bounds b h₁ sm bd g hp reg p
  obtain ⟨s⟩ := p.solve n
  obtain ⟨j,out⟩ := density b h₁ sm bd g hp reg p n s
  exact s.witnesses p.safe.widths hc sm j out

#print axioms prepared_uniform
#print axioms PreparedColumn.trace_bound
#print axioms cofinal_geometry
#print axioms PreparedColumn.solve
#print axioms uniform_of_local
end OPAC038.Torus.Iterated.Fitted.Outside

