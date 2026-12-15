import FittedSafe
import FittedEntries
import FittedMissing
import EmpiricalKernels

/-! Apply the reflected analytic transport to the actual source and reference
laws. Keep the original linear term, including the top slope, separate
from the real trace correction on the exterior. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled Coupled.Reality FittedReference
open scoped ComplexConjugate

variable {a : Sample} {f : ℕ → ℕ} {R C : ℝ}

/-- A parametrisation of the projected solution, before and after the
common translation. The affine identity is on the entire disk. -/
structure Solution (a : Sample) (f : ℕ → ℕ) (R : ℝ) where
  v : Index a → Disk R
  analytic : v ∈ analyticSet (Index a) R
  small : ‖v‖ ≤ 1/8
  symmetric : Reality.Symmetric v
  fixed : Coupled.iterate (laws a R) (first a) ((fittedSource a f).gradient (laws a R)) v = v
  mean : (∫ z, Coupled.ext (v (first a)) z ∂laws a R (first a)) = 0
  U : Fields a R
  shift : U.u = Reality.centred (fittedSource a f).width (first a) v
  symmetry : Reality.Symmetric U.u
  offset : Index a → ℂ
  slope : Index a → ℂ
  later : ∀ i, i ≠ first a → slope i = 0
  pureSlope : ∀ i, (slope i).re = 0
  affine : ∀ i (x : ℂ), ‖x‖ ≤ 16*R →
    -(x+Coupled.ext (v i) x)^2/2 +
      (fittedSource a f).gradient (laws a R) v i (x+Coupled.ext (v i) x) + x^2/2 +
      2*Coupled.J (laws a R i) (Coupled.ext (v i)) x = offset i + slope i*x

theorem Safe.solution (h : Safe a f R) {b q : Index a → ℝ} {k : Index a → Index a → ℝ}
    (d : (fittedSource a f).Bounds (laws a R) R b q k) :
    Nonempty (Solution a f R) := by
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a h.widths.one
  obtain ⟨v,hv,bv,rv,fix,_,mean,aff,hu,bu,ru,zero⟩ :=
    FiniteSource.transport_centred d h.branch (symm a h.widths.one) h.widths.rad_pos h.widths.rad_le
  choose c t hc using aff
  exact ⟨⟨v,hv,bv,rv,fix,mean,⟨_,hu,bu,zero⟩,rfl,ru,c,t,
    fun i => (hc i).1,fun i => (hc i).2.1,fun i => (hc i).2.2⟩⟩

namespace Solution
variable (s : Solution a f R) (w : Widths a f R)

abbrev geometry := w.geom s.U

def pairLogs (x : Circles a) : LogPairs a :=
  missingLogs f s.U ((s.geometry w).savedEntry x)

theorem pairLogs_bound (x : Circles a) (i : Index a) (v q : Fin (a.fittedPlan.ks.get i)) :
    ‖s.pairLogs w x i v q‖ ≤ 1/2 :=
  missingLogs_bound w s.U _ ((s.geometry w).saved_bound x) i v q

theorem exact_trace (t : ℝ) :
    ‖Complex.exp (s.slope (first a) * t)‖ = 1 := by
  rw [Complex.norm_exp,pure_trace (s.pureSlope _),Real.exp_zero]

/-- The exterior test uses only a scalar modulus for the modified product.
Its slope, coordinates and missing logarithms are fixed by the solution.
Real parts suffice even if the modified product has an unknown phase. -/
def Exterior (C c : ℝ) : Prop :=
  let g := s.geometry w
  ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
    rawF a f g.D (rank_eq a) (pack a x) ≠ 0 →
    (∀ i, Function.Injective (x i)) →
      ∃ (P : Index a → ℂ) (E : ℂ),
        (∀ i, ‖P i‖ ≤ C * step a.M * (g.records x i).fluct) ∧
        ‖E‖ ≤ C * step a.M * g.fluctTotal x ∧
        ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
          exp (-8 * Iterated.price (a:=a) (g.deleted x)) *
          (c * g.Wret x * exp (g.Gsq x/2 + (∑ i, P i).re + E.re -
            (defect a (g.deleted x) (s.pairLogs w x)).re))

theorem analytic_outside {c : ℝ} (hc : 0 < C) (sm : Small a (chargeConstant C))
    (h : s.Exterior w C c) : (s.geometry w).AnalyticOutside f c := by
  let g := s.geometry w
  change g.AnalyticOutside f c
  unfold Geometry.AnalyticOutside
  unfold Exterior at h
  filter_upwards [h] with x hx
  intro he hz hi
  obtain ⟨P,E,hP,hE,loss⟩ := hx he hz hi
  let β := s.slope (first a)
  let t := (N a:ℝ) * (g.firstData x).trace
  have hb : β.re = 0 := s.pureSlope _
  refine ⟨s.pairLogs w x,P,E,β,0,t,_,fun i v q _ => s.pairLogs_bound w x i v q,
    fun i => (hP i).trans (Geometry.fluct_coeff hc sm _ (g.records x i).fluct_nn),
    hE.trans (Geometry.fluct_coeff hc sm _ (g.all_fluct x)),?_,loss,?_⟩
  · apply Complex.ext <;> simp [hb]
  · rw [Complex.norm_exp, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.add_re,
      pure_trace hb,Complex.ofReal_re,zero_add]

theorem witnesses (hc : 0 < C) (sm : Small a (chargeConstant C))
    (j : Spin.SeriesJet f (s.geometry w).D C R (topTurns a f) (s.geometry w).scales)
    (out : s.Exterior w C j.scalar) :
    ∃ (g : Geometry a) (c : ℝ) (p : Pieces a), g.Floors ∧ g.D.Small ∧
      Tied g.D g.scales ∧ Slices f g.D C g.L g.t c g.scales p ∧ g.AnalyticOutside f c := by
  obtain ⟨l,d,t⟩ := w.first_three s.U
  exact ⟨s.geometry w,j.scalar,j.pieces,l,d,t,j.slices hc sm,s.analytic_outside w hc sm out⟩

#print axioms Safe.solution
#print axioms pairLogs_bound
#print axioms exact_trace
#print axioms analytic_outside
#print axioms witnesses
end Solution
end OPAC038.Torus.Iterated.Fitted.Outside

