import SpinWeight

/-!
# Rotation invariance on the actual two-stage contour
The first block displacement is equivariant, including its transition
window. The shifted chart need not be continuous in the first angles.
The determinant is handled by translation of the real pullback, so no
pointwise differentiability of the selected pivot is required.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character Reflection EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r n : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}

open Mollify
variable {i j : ℕ}

theorem wide_rot (hi : 0 < i) (τ ρ : ℝ) (x : T i) (b : UnitAddCircle) :
    Stage.Pivot.wide hi τ ρ (rot x b) = Stage.Pivot.wide hi τ ρ x + b := by
  have e : Stage.Pivot.energy τ ρ (rot x b) = Stage.Pivot.energy τ ρ x := by
    funext k
    simp only [Stage.Pivot.energy,Stage.Pivot.cost,rot,dist_add_right]
  have h := Stage.Pivot.index_spec hi (Stage.Pivot.energy τ ρ) (rot x b)
  have p : Stage.Pivot.index hi (Stage.Pivot.energy τ ρ) (rot x b) =
      Stage.Pivot.index hi (Stage.Pivot.energy τ ρ) x := by
    apply Stage.Pivot.unique _ (Stage.Pivot.index_spec _ _ _)
    unfold Stage.Pivot.first at h ⊢
    rw [e] at h
    exact h
  unfold Stage.Pivot.wide Stage.Pivot.centre
  rw [p]
  rfl

variable (D : Input i j)

theorem centre_rot (x : T i) (b : UnitAddCircle) :
    D.centre (rot x b) = D.centre x + b := by
  have z : rot x b ∈ D.narrow ↔ x ∈ D.narrow := by
    change rad (rot x b) < _ ↔ rad x < _
    unfold rot
    rw [rad_rotate]
  by_cases h : x ∈ D.narrow
  · rw [D.centre_narrow (z.mpr h),D.centre_narrow h]
    obtain ⟨s,rfl⟩ := lifts b
    exact pivot_rotate D.small (D.narrow_active h) s
  · rw [D.centre_wide (mt z.mp h),D.centre_wide h,wide_rot]

theorem top_rot (k : Fin i) (x : T i) (b : UnitAddCircle) :
    D.top k (rot x b) = D.top k x := by
  change gate D.b (rot x b) • D.topFn k (rot x b k - pivot D.b (rot x b)) =
    gate D.b x • D.topFn k (x k - pivot D.b x)
  have e : gate D.b (rot x b) = gate D.b x := by
    unfold gate rot
    rw [rad_rotate]
  rw [e]
  by_cases g : gate D.b x = 0
  · rw [g,zero_smul,zero_smul]
  · obtain ⟨s,rfl⟩ := lifts b
    have t := pivot_rotate D.small (gate_active D.small D.hi g) s
    unfold rot
    rw [t,add_sub_add_right_eq_sub]

theorem jac_top_rot (x : T i) (b : UnitAddCircle) :
    derivDet D.top (rot x b) = derivDet D.top x := by
  have e (k : Fin i) :
      fderiv ℝ (D.top k ∘ turns) (pick (rot x b)) =
      fderiv ℝ (D.top k ∘ turns) (pick x) := by
    have z : (fun v => (D.top k ∘ turns) (pick (rot x b) + v)) =
        (fun v => (D.top k ∘ turns) (pick x + v)) := by
      funext v
      simp only [Function.comp_apply,turns_add,picked]
      rw [show rot x b + turns v = rot (x + turns v) b from
        funext (fun a => add_right_comm _ _ _),top_rot]
    have t := congrArg (fun F => fderiv ℝ F (0:E i)) z
    simpa only [fderiv_comp_add_left,add_zero] using t
  simp only [derivDet,matrix,e]

theorem jac_rot (hr : r = i+j) (x : T i) (y : T j) (b : UnitAddCircle) :
    (D.contour hr).jac (rot x b,y) = (D.contour hr).jac (x,y) := by
  rw [D.jac_eq,D.jac_eq,jac_top_rot]

theorem radius_rot (hr : r = i+j) (x : T i) (y : T j) (b : UnitAddCircle) :
    (D.contour hr).radius (rot x b,y) = (D.contour hr).radius (x,y) := by
  subst r
  have e : Mollify.shifted D.top D.topBase (rot x b) = Mollify.shifted D.top D.topBase x := by
    funext k
    simp only [Mollify.shifted,top_rot]
  rw [D.radius_eq,D.radius_eq,e]

theorem angle_rot (hr : r = i+j) (x : T i) (y : T j) (b : UnitAddCircle) :
    (D.contour hr).angle (rot x b,y) = rot ((D.contour hr).angle (x,y)) b := by
  subst r
  rw [D.angle_eq,D.angle_eq,centre_rot]
  funext k
  cases k using Fin.addCases with
  | left a => simp only [Stage.joinAngles,Fin.append_left,rot]
  | right a => simp only [Stage.joinAngles,Fin.append_right,rot,Pi.add_apply,add_assoc]

theorem raw_rot (a : Sample) (hr : rank a.row = i+j)
    (hf : Profile a.n f) (h1 : 1 ≤ f 1)
    (x : T i) (y : T j) (b : UnitAddCircle) :
    rawF a f D hr (rot x b,y) = rawF a f D hr (x,y) := by
  unfold rawF chart Stage.density
  rw [jac_rot,radius_rot,angle_rot,weight_rot (row:=a.row) _ _ _ a.fit.valid.1 a.fit.last a.len hf h1]

theorem pulled_rot {a : Sample} (D : Angles a)
    (hf : Profile a.n f) (h1 : 1 ≤ f 1)
    (t : ℝ) (s y : Fin (tail a) → ℝ) (x : Coord a (first a)) (b : UnitAddCircle) :
    pulled a f D t s y x b = pulled a f D t s y x 0 := by
  unfold pulled
  have e (v : R (topDim a)) : centred v b = rot (centred v 0) b := by
    funext k
    simp only [centred,rot,add_zero]
  rw [e,raw_rot D a _ hf h1]

theorem factors_zero {a : Sample} {B L t c : ℝ} {D : Angles a}
    {s : Fin (tail a) → ℝ} {e : Fin (tail a) ≃ Key (laterDim a)}
    {H : LocalLog a B L (traceRegion D t)}
    (hf : Profile a.n f) (h1 : 1 ≤ f 1) :
    Factors f D t s c e H ↔
      ∀ y, (∀ k, |y k| < L) → ∀ x ∈ traceRegion D t,
        pulled a f D t s y x 0 = c • H.value ((coords a e).symm (x,y)) := by
  constructor
  · exact fun h y hy x hx => h y hy x hx 0
  · intro h y hy x hx b
    rw [pulled_rot D hf h1, h y hy x hx]

#print axioms factors_zero
#print axioms centre_rot
#print axioms jac_top_rot
#print axioms raw_rot
#print axioms pulled_rot

end OPAC038.Torus.Iterated.Fitted.Spin
