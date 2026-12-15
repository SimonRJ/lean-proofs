import QuantBands
import QuantDepthSplit

/-! Separate all high and low powers from the exact raw density.
The zero tests are performed on the original product before removing
any factor. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open Character Reflection EqualBlock
variable {R : ℝ}
namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def outside : ℝ :=
  Bands.outsidePart a (p.physicalRadius U x) (p.physicalAngle U x)
    ((chart a (p.safe.widths.geom U).D (rank_eq a)).jac (pack a x))

def paid : ℝ :=
  let g := p.safe.widths.geom U
  scaledPairs (topTau a f) (g.frameX x) (p.frameRad U x) (p.frameArg U x) (g.frameI x) *
   exp (-(a.x:ℝ) * ∑ i, p.frameRad U x i) *
     ∏ e ∈ p.selected U x, p.crossFactor U x e

theorem outside_nonneg : 0 ≤ p.outside U x := by
  unfold outside Bands.outsidePart
  positivity

theorem trace_exact (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    let g := p.safe.widths.geom U
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ =
      p.outside U x *
      Bands.tracePart (p.physicalRadius U x) (p.physicalAngle U x) f (standard a.M) *
      Shift.rawProduct (index a.u) (standard a.M) f (g.frameX x)
        (p.frameRad U x) (p.frameArg U x) (p.laterA U x) := by
  intro g
  have h := (p.physical_split U x).high a.S.toSampling hf reg.estimates
  rw [Bands.trace_formula (Bands.cutoff_pos a)]
  unfold physicalRadius physicalAngle at h ⊢
  simp only [rawF,chart,Stage.density,outside,Bands.outsidePart,physicalRadius,
    physicalAngle,weight,polynomial,norm_mul,norm_pow,g,h]
  unfold Bands.Rank
  ring

theorem density_paid (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    let g := p.safe.widths.geom U
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ * p.paid U x =
      p.outside U x * p.bandActual U x := by
  intro g
  rw [trace_exact p U x hf reg]
  unfold paid bandActual highActual
  dsimp only
  rw [topWeight]
  ring

theorem cross_pos (reg : Sweep.Regular (index a.u) a.M f) :
    0 < ∏ e ∈ p.selected U x, p.crossFactor U x e := by
  apply prod_pos
  intro e he
  have h := p.radialFactor_pos U x reg e he
  change 0 < 1 - ‖p.physicalNode U x e.1‖ / ‖p.physicalNode U x e.2‖ at h
  have d := norm_sub_norm_le (1:ℂ) (p.physicalNode U x e.1 / p.physicalNode U x e.2)
  rw [norm_one,norm_div] at d
  exact h.trans_le d

theorem paid_pos (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (hz : rawF a f (p.safe.widths.geom U).D (rank_eq a) (pack a x) ≠ 0) :
    0 < p.paid U x := by
  let g := p.safe.widths.geom U
  have ht : 0 < topTau a f := by
    have hp := topMoment_pos hf reg
    have hn : 0 < N a := by unfold N Saddle.startBlock; positivity
    unfold topTau; positivity
  refine mul_pos (mul_pos ?_ (exp_pos _)) (p.cross_pos U x reg)
  unfold scaledPairs
  refine prod_pos fun i _ => prod_pos fun j _ => ?_
  split
  · rename_i hit
    refine div_pos (norm_pos_iff.mpr ?_) ht
    intro bad
    have t : touched a.M (g.frameX x) (p.frameRad U x) (p.frameArg U x) (g.frameI x) = 0 := by
      unfold touched
      apply prod_eq_zero (mem_univ i)
      apply prod_eq_zero (mem_univ j)
      rw [if_pos hit,bad,norm_zero,zero_div]
    have mp : 0 < a.M := by have := big_M a.S.toSampling;omega
    have k := (p.physical_split U x).vanish mp t
    have v : p.outside U x = 0 := by
      unfold outside Bands.outsidePart Bands.Rank
      rw [k,norm_zero,mul_zero,zero_mul]
    have e := p.trace_exact U x hf reg
    dsimp only at e
    simp only [v,zero_mul,norm_eq_zero] at e
    exact hz e
  · exact one_pos

#print axioms trace_exact
#print axioms density_paid
#print axioms paid_pos
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside

