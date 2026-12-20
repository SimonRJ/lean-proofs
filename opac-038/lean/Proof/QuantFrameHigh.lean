import QuantFrameNodes

/-! Physical high-band comparison. Its two suffix lists and all top
motions come directly from the fitted column. Only the distribution-free
far-count convention of Bands.FarCase remains visible. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Clipped Outlier Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

open Bands

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def highActual : ℝ :=
  let g := p.safe.widths.geom U
  scaledPairs (topTau a f) (g.frameX x) (p.frameRad U x) (p.frameArg U x) (g.frameI x) *
    topWeight (index a.u) (standard a.M) f a.x
      (g.frameX x) (p.frameRad U x) (p.frameArg U x) (p.laterA U x)

def highReference : ℝ :=
  let g := p.safe.widths.geom U
  topWeight (index a.u) (standard a.M) f a.x
    (Outlier.replace (g.frameX x) (g.frameI x))
    (Outlier.replace (p.frameRad U x) (g.frameI x))
    (Outlier.replace (p.frameArg U x) (g.frameI x)) (p.laterB U x)

def frameCost : ℝ :=
  let g := p.safe.widths.geom U
  1/(a.M:ℝ) - (removed (a:=a) (g.deleted x) (first a):ℝ)*N a*R^2/45035996273704960

theorem actualFrame_m (hR : 10^15 ≤ R) (hf : Profile a.n f)
    (reg : Sweep.Regular (index a.u) a.M f) (hx : (p.safe.widths.geom U).FrameRegular x) :
    (p.actualFrame U x hR hf reg hx).m =
      removed (a:=a) ((p.safe.widths.geom U).deleted x) (first a) :=
  (p.safe.widths.geom U).frame_miss x

theorem highReference_nonneg : 0 ≤ p.highReference U x :=
  topWeight_nonneg _ _ _ _ _ _ _ _

end PreparedColumn

theorem frame_high_bound (R : ℝ) (hR : 10^15 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, ∀ hf : Profile a.n f,
      ∀ reg : Sweep.Regular (index a.u) a.M f,
      ∀ (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)
        (hx : (p.safe.widths.geom U).FrameRegular x),
        ∀ b, FarCase (p.actualFrame U x hR hf reg hx) b →
        p.highActual U x ≤ exp (p.frameCost U x -
           (b:ℝ)*a.M/(274877906944*N a)) * p.highReference U x := by
  obtain ⟨m,hm⟩ := high_at_width hR
  refine ⟨m,?_⟩
  intro a ha f hf reg p U x hx b hb
  have h := hm a f ha hf reg _ hb
  rw [p.actualFrame_m U x hR hf reg hx] at h
  exact h

theorem frame_high (R : ℝ) (hR : 10^15 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      ∀ (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a),
        (p.safe.widths.geom U).FrameRegular x →
        p.highActual U x ≤ exp (p.frameCost U x) * p.highReference U x := by
  obtain ⟨m,hm⟩ := frame_high_bound R hR
  refine ⟨m,?_⟩
  intro a ha f hf reg p U x hx
  obtain ⟨b,hb⟩ := exists_far (p.actualFrame U x hR hf reg hx)
  refine (hm a ha f hf reg p U x hx b hb).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (sub_le_self _ (by positivity))) (p.highReference_nonneg U x)

#print axioms PreparedColumn.actualFrame_m
#print axioms frame_high_bound
#print axioms frame_high
end OPAC038.Torus.Iterated.Fitted.Outside

