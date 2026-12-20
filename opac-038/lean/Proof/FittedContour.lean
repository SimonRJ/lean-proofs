import BlockContour
import WidthOrder
import CutoffField

/-! Contours at the fitted scales of a regular column. All choices of
analytic fields in the indicated ball are allowed. The angular variables
are measured in turns and the pivot energy in radians. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def turnsAt (a : Sample) (f : ℕ → ℕ) : Index a → ℝ :=
  Fin.cons (α:=fun _ : Fin (a.tail.length+1) => ℝ) (topTurns a f) (laterTurns a widthJ)

theorem turnsAt_first (a : Sample) (f : ℕ → ℕ) : turnsAt a f (first a) = topTurns a f := rfl

theorem turnsAt_later (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) :
    turnsAt a f i.succ = laterTurns a widthJ i :=
  Fin.cons_succ _ _ _

theorem turnsAt_min (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M) :
    ∀ i, turnsAt a f (first a) ≤ turnsAt a f i := by
  rw [turnsAt_first]
  intro i
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero => exact le_rfl
  | succ i =>
    rw [turnsAt_later]
    exact topTurns_le_later hf reg bd i

structure Widths (a : Sample) (f : ℕ → ℕ) (R : ℝ) : Prop where
  large : 10^6 ≤ R
  ht : 0 < topTurns a f
  floor : 1/(a.M:ℝ)^3 ≤ topTurns a f
  small : topTurns a f * R ≤ 1/2000
  later : ∀ i, 1/(a.M:ℝ)^3 ≤ laterTurns a widthJ i ∧
    0 < laterTurns a widthJ i ∧ laterTurns a widthJ i * R ≤ 1/2000
  least : ∀ i, turnsAt a f (first a) ≤ turnsAt a f i

theorem widths_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f → Widths a f R := by
  obtain ⟨m₀,h₀⟩ := topTurns_small (R:=R) (by linarith)
  obtain ⟨m₁,h₁⟩ := laterTurns_bounds R hR widthJ widthJ_bounds
  refine ⟨max m₀ m₁,?_⟩
  intro b hm bd g hf reg
  obtain ⟨h,k⟩ := max_le_iff.mp hm
  obtain ⟨p,l,_⟩ := topTurns_bounds hf reg
  exact ⟨hR,p,l,h₀ b g h hf reg,h₁ b k bd,turnsAt_min hf reg bd⟩

/-- A centred analytic displacement, before the physical angular cutoff. -/
structure Fields (a : Sample) (R : ℝ) where
  u : Index a → Disk R
  holo : u ∈ analyticSet (Index a) R
  bound : ‖u‖ ≤ 1/4
  anchor : Coupled.ext (u (first a)) 0 = 0

def Fields.zero (a : Sample) (R : ℝ) : Fields a R where
  u := 0
  holo := zero_analytic _ _
  bound := by simp
  anchor := by simp [ext_zero]

namespace Widths
variable (w : Widths a f R) (U : Fields a R)
include w in
theorem one : 1 ≤ R := by linarith only [w.large]

def contour : BlockContour a where
  R := R
  t := topTurns a f
  s := laterTurns a widthJ
  τ := topTau a f
  ρ := N a / √(a.M:ℝ)
  top := BlockField.ofDepth 0 (by norm_num)
    (Cutoff.field (topTurns a f) (U.u (first a))) _
    (Cutoff.lip w.one w.ht w.small _ ((norm_le_pi_norm U.u _).trans U.bound) (U.holo _))
    (Cutoff.norm_small w.one w.ht w.small _ ((norm_le_pi_norm U.u _).trans U.bound))
  later := fun i => BlockField.ofLater a i
    (Cutoff.field (laterTurns a widthJ i) (U.u i.succ)) _
    (Cutoff.lip w.one (w.later i).2.1 (w.later i).2.2 _
      ((norm_le_pi_norm U.u _).trans U.bound) (U.holo _))
    (Cutoff.norm_small w.one (w.later i).2.1 (w.later i).2.2 _
      ((norm_le_pi_norm U.u _).trans U.bound))
  large := w.large
  ht := w.ht
  hs := fun i => (w.later i).2.1
  tf := w.floor
  sf := fun i => (w.later i).1
  tn := w.small
  sn := fun i => (w.later i).2.2

abbrev geom : Geometry a := (w.contour U).geometry

theorem top_zero (k : Fin (topDim a+1)) :
    (w.geom U).D.topFn k 0 = 0 := by
  have h := Cutoff.on_inner w.one w.ht w.small (U.u (first a)) (x:=0)
    (by rw [abs_zero]; linarith only [w.one])
  simp only [mul_zero,AddCircle.coe_zero,Complex.ofReal_zero,U.anchor] at h
  exact h

theorem top_inner (k : Fin (topDim a+1)) {x : ℝ} (hx : |x| ≤ R) :
    (w.geom U).D.topFn k ((topTurns a f*x:ℝ) : UnitAddCircle) =
      (topTurns a f:ℂ) * Coupled.ext (U.u (first a)) x :=
  Cutoff.on_inner w.one w.ht w.small _ hx

theorem later_inner (k : Fin (tail a)) {x : ℝ} (hx : |x| ≤ R) :
    let i := (byBlock a k).1
    (w.geom U).D.laterFn k ((laterTurns a widthJ i*x:ℝ) : UnitAddCircle) =
      (laterTurns a widthJ i:ℂ) * Coupled.ext (U.u i.succ) x :=
  Cutoff.on_inner w.one (w.later _).2.1 (w.later _).2.2 _ hx

theorem first_three :
    (w.geom U).Floors ∧ (w.geom U).D.Small ∧ Tied (w.geom U).D (w.geom U).scales :=
  ⟨(w.contour U).floors,(w.contour U).small,(w.contour U).tied⟩
end Widths

theorem uniform_geometry (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ U : Fields a R, ∃ g : Geometry a,
          g.L = R ∧ g.t = topTurns a f ∧ g.s = laterTurns a widthJ ∧
          g.D.τ = topTau a f ∧ g.D.ρ = N a / √(a.M:ℝ) ∧
          g.Floors ∧ g.D.Small ∧ Tied g.D g.scales ∧
          (∀ k, g.D.topFn k 0 = 0) ∧
          (∀ k x, |x| ≤ R → g.D.topFn k ((g.t*x:ℝ) : UnitAddCircle) =
            (g.t:ℂ) * Coupled.ext (U.u (first a)) x) ∧
          (∀ (k : Fin (tail a)) (x : ℝ), |x| ≤ R →
            g.D.laterFn k ((g.scales k*x:ℝ) : UnitAddCircle) =
              (g.scales k:ℂ) * Coupled.ext (U.u (byBlock a k).1.succ) x) := by
  obtain ⟨m,H⟩ := widths_uniform R hR
  refine ⟨m,?_⟩
  intro b hm bd p hf reg V
  have w := H b hm bd p hf reg
  obtain ⟨lb,sm,tie⟩ := w.first_three V
  exact ⟨w.geom V,rfl,rfl,rfl,rfl,rfl,lb,sm,tie,w.top_zero V,
    fun k _ h => w.top_inner V k h,fun k _ h => w.later_inner V k h⟩

#print axioms turnsAt_min
#print axioms widths_uniform
#print axioms Fields.zero
#print axioms Widths.first_three
#print axioms uniform_geometry
end OPAC038.Torus.Iterated.Fitted.Outside

