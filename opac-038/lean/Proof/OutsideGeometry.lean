import OutsideLaterChoice
import OutsideTopChoice

/-! A single explicit majorant for the actual iterated contour. The
only pointwise input is evaluated on the deletion set selected at the
given point. Even a full deletion of a block is permitted. -/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample}

/-- All widths are in turns. The constant 1/2304 is the allowed
exponential coefficient in the compact deletion estimates. -/
structure Geometry (a : Sample) where
  D : Angles a
  L : ℝ
  t : ℝ
  s : Fin a.tail.length → ℝ
  large : 10^6 ≤ L
  ht : 0 < t
  db : D.b = t * L
  dn : D.b ≤ 1/2000
  hs : ∀ i, 0 < s i
  hw : ∀ i, s i * L ≤ 1/2000

namespace Geometry
variable (g : Geometry a)

def scales (b : Fin (tail a)) := g.s (byBlock a b).1
def radii (b : Fin (tail a)) := g.scales b * g.L
def core := g.D.core g.radii
def deleted (x : Circles a) := pickedSet g.D g.radii (pack a x)

def factors (J : Deleted a) : Marginal a :=
  Fin.cons (α:=fun i : Fin (a.tail.length+1) => T (width a i) → ℝ)
    (topChoice g.D g.L g.t (1/2304) J)
    (fun i => laterChoice a g.L (g.s i) (1/2304) J i)

theorem all_certified (J : Deleted a) (i : Index a) :
    Certified a (traceRegion g.D g.t) g.L J i (g.factors J i) := by
  induction i using Fin.cases with
  | zero => exact topChoice_certified g.D J g.large g.ht g.db (by norm_num) le_rfl
  | succ i =>
    obtain ⟨low,up⟩ := trace_boxes g.D g.ht g.db
    exact laterChoice_certified J i g.large low up (g.hs i) (g.hw i) (by norm_num) le_rfl

def reference (x : Circles a) := ∏ i, g.factors (g.deleted x) i (x i)
def scale (c : ℝ) := massScale a g.t g.scales c
def mass (c : ℝ) := g.scale c * partitionProduct a (traceRegion g.D g.t) g.L

theorem reference_nonneg (x : Circles a) : 0 ≤ g.reference x :=
  prod_nonneg fun i _ => (g.all_certified _ i).nn _

theorem scale_pos {c : ℝ} (hc : 0 < c) : 0 < g.scale c := by
  have sp : 0 < ∏ i, g.scales i := prod_pos fun i _ => g.hs _
  have tp := g.ht
  unfold scale massScale
  positivity

theorem mass_pos {c : ℝ} (hc : 0 < c) : 0 < g.mass c := by
  obtain ⟨l,u⟩ := trace_boxes g.D g.ht g.db
  exact mul_pos (g.scale_pos hc) (partition_pos a _ _ g.large l u)

def Pointwise (F : Space a → ℂ) (c : ℝ) : Prop :=
  ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
    ‖F (pack a x)‖ ≤ exp (-(11/2)*Iterated.price (a:=a) (g.deleted x)) *
       g.scale c * g.reference x

theorem integral_bound {F : Space a → ℂ} {c : ℝ} (hc : 0 < c) (hf : Integrable F)
    (h : g.Pointwise F c) :
    (∫ z in g.coreᶜ, ‖F z‖) ≤ 2/(a.M:ℝ)^2 * g.mass c :=
  angular_tail g.D g.radii (g.scale_pos hc).le hf g.factors (fun J _ => g.all_certified J) h

theorem raw_bound {f : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (h : g.Pointwise (rawF a f g.D (rank_eq a)) c) :
    (∫ z in g.coreᶜ, ‖rawF a f g.D (rank_eq a) z‖) ≤ 2/(a.M:ℝ)^2 * g.mass c :=
  g.integral_bound hc (Stage.moments_AB a.n f a.row a.ks (g.D.contour (rank_eq a)) a.len a.same).1 h
#print axioms all_certified
#print axioms raw_bound
end Geometry

end OPAC038.Torus.Iterated.Fitted.Outside

