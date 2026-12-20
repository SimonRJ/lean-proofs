import StageSplit
import SaddleChart

/-!
# The clipped top chart and shifted later circles

All displacement functions in this file are in turns. The cap in the
energy has width τ in radians. The top cutoff b is in turns, so in the
application 2π b = R τ. The balanced pivot uses the piecewise linear
taper of Clipped.saw. A single pivot in the wide region is chosen by
the first minimum over the top labels. Only the top displacement is
gated. The suffix variables are relative angles in both regions.
-/

noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Stage.ClippedProduct
open Character Reflection EqualBlock WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {i j r : ℕ}


structure Input (i j : ℕ) where
  hi : 0 < i
  b : ℝ
  small : Clipped.Cut b
  τ : ℝ
  ρ : ℝ
  topBase : Radii
  laterBase : Radii
  topFn : Fin i → UnitAddCircle → ℂ
  laterFn : Fin j → UnitAddCircle → ℂ
  K : ℝ
  L : NNReal
  L' : NNReal
  bound : ∀ a z, ‖topFn a z‖ ≤ K
  topLip : ∀ a, LipschitzWith L (topFn a)
  laterLip : ∀ a, LipschitzWith L' (laterFn a)

namespace Input
variable (d : Input i j)

def narrow : Set (T i) := {x | Clipped.rad x < d.b/16}

theorem narrow_open : IsOpen d.narrow := by
  have lip : LipschitzWith 1 (Clipped.rad (N:=i)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using Clipped.rad_lip x y
  exact isOpen_lt lip.continuous continuous_const

theorem narrow_active {x : T i} (h : x ∈ d.narrow) : Clipped.Active d.b x := by
  apply Clipped.active_of_lt d.hi
  change Clipped.rad x < d.b / 16 at h
  linarith only [h,d.small.pos]

open scoped Classical in
def centre : T i → UnitAddCircle :=
  d.narrow.piecewise (Clipped.pivot d.b) (Pivot.wide d.hi d.τ d.ρ)

theorem centre_measurable : Measurable d.centre := by
  classical
  exact Pivot.switch_measurable d.hi d.τ d.ρ d.narrow_open.measurableSet _
    ((Clipped.pivot_continuous d.small).mono fun _ h => d.narrow_active h)

theorem centre_narrow {x : T i} (h : x ∈ d.narrow) :
    d.centre x = Clipped.pivot d.b x :=
  by simp [centre, Set.piecewise, h]

theorem centre_wide {x : T i} (h : x ∉ d.narrow) :
    d.centre x = Pivot.wide d.hi d.τ d.ρ x :=
  by simp [centre, Set.piecewise, h]

theorem trace {x : T i} (h : x ∈ d.narrow) :
    10 * (Clipped.inside d.b x)ᶜ.card ≤ i ∧
    |∑ a ∈ Clipped.inside d.b x, Clipped.rel (x a-d.centre x)| ≤
      ((Clipped.inside d.b x)ᶜ.card:ℝ)*d.b := by
  rw [d.centre_narrow h]
  exact ⟨Clipped.outliers d.small (d.narrow_active h),
    Clipped.trace_control d.small (d.narrow_active h)⟩

theorem wide_few {x : T i} (h : x ∉ d.narrow) (z : UnitAddCircle) :
    10 * (univ.filter (fun a => dist (x a) z < d.b/16)).card ≤ 9*i := by
  classical
  let s := univ.filter (fun a => dist (x a) z < d.b/16)
  by_contra! many
  change 9*i < 10*s.card at many
  obtain ⟨a,ha,maximal⟩ := exists_max_image s (fun a => dist (x a) z)
    (card_pos.mp (by omega))
  have v : dist (x a) z ∈ Clipped.radii x :=
    ⟨dist_nonneg,z,s,many.le,maximal⟩
  exact h ((csInf_le (Clipped.below x) v).trans_lt (mem_filter.mp ha).2)

theorem wide_penalty {x : T i} (h : x ∉ d.narrow)
    (ht : 0 < d.τ) (hc : 2*Real.pi*(d.b/16)/d.τ ≤ d.ρ⁻¹) :
    (i:ℝ)^2 * (2*Real.pi*(d.b/16)/d.τ)^2 ≤
      10 * ∑ b, ∑ a, Pivot.cost d.τ d.ρ x a b := by
  have hb := d.small.pos
  refine Pivot.many_separations ht (by positivity) hc x ?_
  intro b
  have hp : 0 < 2*Real.pi := by positivity
  have equiv (z : ℝ) : 2 * Real.pi * z < 2 * Real.pi * (d.b / 16) ↔ z < d.b / 16 := by
    constructor
    · intro hz
      by_contra! bad
      exact not_le_of_gt hz (mul_le_mul_of_nonneg_left bad hp.le)
    · exact fun hz => mul_lt_mul_of_pos_left hz hp
  simpa only [div_mul_cancel₀ _ ht.ne', equiv] using
    (show 10 * (univ.filter (fun a => dist (x a) (x b) < d.b/16)).card ≤ 9*i
     from d.wide_few h (x b))

theorem wide_far {x : T i} (h : x ∉ d.narrow) (s : Finset (Fin i))
    (far : ∀ a ∈ s, d.ρ⁻¹ ≤ 2 * Real.pi * dist (x a) (d.centre x) / d.τ) :
    (i:ℝ) * (s.card * (d.ρ⁻¹)^2) ≤ ∑ b, ∑ a, Pivot.cost d.τ d.ρ x a b := by
  rw [d.centre_wide h] at far
  exact Pivot.wide_cost d.hi d.τ d.ρ x s far

def top : Fin i → T i → ℂ := Mollify.field (le_refl i) d.b d.topFn

def later (a : Fin j) (y : T j) := d.laterFn a (y a)

def topConstant : NNReal :=
  ⟨16/d.b*d.K+17/4*d.L,by
    have hk := (norm_nonneg _).trans (d.bound ⟨0,d.hi⟩ 0)
    have hb := d.small.pos
    positivity⟩

theorem top_lip (a : Fin i) : LipschitzWith d.topConstant (d.top a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  exact Mollify.field_change (le_refl i) d.hi d.small d.bound d.topLip a x y

theorem later_lip (a : Fin j) : LipschitzWith d.L' (d.later a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact ((d.laterLip a).dist_le_mul (x a) (y a)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y a) d.L'.coe_nonneg)

theorem top_narrow {x : T i} (h : x ∈ d.narrow) (a : Fin i) :
    d.top a x = d.topFn a (x a - d.centre x) := by
  rw [d.centre_narrow h]
  change Clipped.gate d.b x • d.topFn a (x a - Clipped.pivot d.b x) = _
  change Clipped.rad x < d.b / 16 at h
  rw [Clipped.gate_full d.small h.le, one_smul]

def topChart := ofChart (Mollify.chart d.topBase d.top_lip)

def laterChart := ofChart (Mollify.chart d.laterBase d.later_lip)

def contour (hr : r = i+j) : Param (T i × T j) r :=
  centred d.topChart d.laterChart d.centre d.centre_measurable hr

theorem angle_eq (x : T i) (y : T j) :
    (d.contour (r:=i+j) rfl).angle (x,y) =
      joinAngles x (y + fun _ => d.centre x) := rfl

theorem radius_eq (x : T i) (y : T j) :
    (d.contour (r:=i+j) rfl).radius (x,y) =
      joinRadii i (Mollify.shifted d.top d.topBase x)
        (Mollify.shifted d.later d.laterBase y) := rfl

theorem jac_eq (hr : r = i+j) (x : T i) (y : T j) :
    (d.contour hr).jac (x,y) =
      Mollify.derivDet d.top x * Mollify.derivDet d.later y := by
  subst r
  rfl

theorem jac_bound (hr : r = i+j) (x : T i) (y : T j) :
    ‖(d.contour hr).jac (x,y)‖ ≤
      (1+2*(d.topConstant:ℝ))^i * (1+2*(d.L':ℝ))^j := by
  rw [d.jac_eq, norm_mul]
  exact mul_le_mul (Mollify.det_size d.top_lip x) (Mollify.det_size d.later_lip y)
    (norm_nonneg _) (by positivity)

theorem AB (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ) (hr : rank row = i+j)
    (lim : ks.sum=rank row) (same : matchesAt (target row) 0 ks) :
    let D := d.contour hr
    let F := density n μ row ks D
    Integrable F ∧ Integrable (fun x => pair D x * F x) ∧
    (∫ x, F x) = (mass ks : ℂ) * (A n row μ : ℂ) ∧
    (∫ x, pair D x * F x) = (mass ks : ℂ) * (B n row μ : ℂ) :=
  moments_AB n μ row ks (d.contour hr) lim same

theorem comparison (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ) (hr : rank row = i+j)
    (lim : ks.sum=rank row) (same : matchesAt (target row) 0 ks)
    (C : Set (T i × T j)) (hc : MeasurableSet C) (X : ℝ) (hX : 0 < X) :
    let D := d.contour hr
    let F := density n μ row ks D
    let q := (rank row : ℝ)^2
    1999 * X ≤ 2000 * (∫ x in C, F x).re →
    (∫ x in C, ‖F x‖) ≤ 2 * X →
    2000 * (∫ x in Cᶜ, ‖F x‖) ≤ X →
    (∀ x ∈ C, ‖pair D x - (q : ℂ)‖ ≤ q / 1000) →
    (∀ x, ‖pair D x - (q : ℂ)‖ ≤ 3 * q) →
    Comparison n row ks μ :=
  centred_comparison d.topChart d.laterChart d.centre d.centre_measurable
    n μ row ks hr lim same C hc X hX

#print axioms centre_measurable
#print axioms trace
#print axioms wide_penalty
#print axioms wide_far
#print axioms top_narrow
#print axioms jac_bound
#print axioms AB
#print axioms comparison

end Input
end OPAC038.Torus.Iterated.Stage.ClippedProduct
