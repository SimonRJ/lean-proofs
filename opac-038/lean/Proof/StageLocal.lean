import StageGeometry

/-!
# Real coordinates and complex Jacobian of the two-stage core

The top block uses trace zero and a separate rotation. Later source angles
are measured from the centre and have diagonal Jacobian. The resulting
factorisation does not differentiate the choice of centre in the second
integration. The measure substitution into compact ensembles is separate.
-/

noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Stage.ClippedProduct.Input
open Character Reflection EqualBlock WindowLaw Deformation
open Clipped Mollify
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {i j r : ℕ}

variable (d : Input i j)

/-- Widths are in turns, and all inequalities for the core are strict. -/
def core (w : Fin j → ℝ) : Set (T i × T j) :=
  {z | z.1 ∈ d.narrow ∧ (∀ a, dist (z.1 a) (d.centre z.1) < d.b) ∧
       (∀ b, dist (z.2 b) 0 < w b)}

theorem core_measurable (w : Fin j → ℝ) : MeasurableSet (d.core w) := by
  unfold core
  rw [Set.setOf_and,Set.setOf_and]
  refine MeasurableSet.inter (measurable_fst d.narrow_open.measurableSet) ?_
  apply MeasurableSet.inter
  · rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro a
    exact measurableSet_lt (((measurable_pi_apply a).comp measurable_fst).dist
      (d.centre_measurable.comp measurable_fst)) measurable_const
  · rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro b
    exact measurableSet_lt (((measurable_pi_apply b).comp measurable_snd).dist
      measurable_const) measurable_const

theorem core_sub_box {w : Fin j → ℝ} (hb : d.b ≤ 1/2000) (hw : ∀ b, w b ≤ 1/2000) :
    d.core w ⊆ d.box :=
  fun _ h => ⟨fun a => (h.2.1 a).le.trans hb,fun b => (h.2.2 b).le.trans (hw b)⟩

def source (w : Fin j → ℝ) (X : E i) (Y : E j) : Prop :=
  ∑ a, X a = 0 ∧ rad (turns X) < d.b/16 ∧
  (∀ a, |X a| < d.b) ∧ ∀ b, |Y b| < w b

def embed (t : ℝ) (X : E i) (Y : E j) : T i × T j :=
  (fun a => turns X a + (t:UnitAddCircle),turns Y)

variable {w : Fin j → ℝ} {X : E i} {Y : E j}

theorem source_centre (h : d.source w X Y) (t : ℝ) :
    d.centre (embed t X Y).1 = (t:UnitAddCircle) := by
  have hb := d.small.pos
  have m : (embed t X Y).1 ∈ d.narrow := by
    change rad (fun a => turns X a + (t:UnitAddCircle)) < _
    rw [rad_rotate]
    exact h.2.1
  have a := active_of_lt (R:=d.b) d.hi (h.2.1.trans (by linarith only [hb]))
  rw [d.centre_narrow m]
  change pivot _ (fun a => turns X a + (t:UnitAddCircle)) = _
  rw [pivot_rotate d.small a t, main_pivot d.small d.hi h.1
    (fun a => (h.2.2.1 a).le) h.2.1.le,zero_add]

theorem turn_dist (t : ℝ) : dist (t:UnitAddCircle) 0 ≤ |t| := by
  have h : CloseMod t 0 |t| := ⟨0, by simp⟩
  simpa using close_iff.mp h

theorem source_core (h : d.source w X Y) (t : ℝ) :
    embed t X Y ∈ d.core w := by
  refine ⟨?_,?_,fun b => (turn_dist _).trans_lt (h.2.2.2 b)⟩
  · change rad (fun a => turns X a + (t:UnitAddCircle)) < _
    rw [rad_rotate]
    exact h.2.1
  · intro a
    rw [d.source_centre h t]
    change dist (turns X a + (t:UnitAddCircle)) (t:UnitAddCircle) < d.b
    simpa only [zero_add] using
      (show dist (turns X a + (t:UnitAddCircle)) (0+(t:UnitAddCircle)) < d.b by
        rw [dist_add_right]
        exact (turn_dist _).trans_lt (h.2.2.1 a))

def relative (x : T i) : E i := fun a => rel (x a-d.centre x)

theorem core_trace {x : T i} {y : T j} (h : (x,y) ∈ d.core w) :
    ∑ a, d.relative x a = 0 := by
  have z : inside d.b x = univ := by
    apply eq_univ_of_forall
    intro a
    have p : dist (x a) (d.centre x) < d.b := h.2.1 a
    rw [d.centre_narrow h.1] at p
    exact mem_filter.mpr ⟨mem_univ _,p.le⟩
  have ht := (d.trace h.1).2
  rw [z,compl_univ,card_empty,Nat.cast_zero,zero_mul] at ht
  exact abs_nonpos_iff.mp ht

theorem core_repr {x : T i} {y : T j} (h : (x,y) ∈ d.core w) :
    d.source w (d.relative x) (fun b => rel (y b)) ∧
    embed (rel (d.centre x)) (d.relative x) (fun b => rel (y b)) = (x,y) := by
  have et : (fun a => turns (d.relative x) a + (rel (d.centre x):UnitAddCircle)) = x := by
    funext a
    simp only [turns,relative,cast_rel,sub_add_cancel]
  have ey : turns (fun b => rel (y b)) = y := funext (fun b => cast_rel (y b))
  refine ⟨⟨d.core_trace h,?_,?_,?_⟩,?_⟩
  · rw [← rad_rotate _ (rel (d.centre x):UnitAddCircle),et]
    exact h.1
  · intro a
    rw [relative,abs_rel,← dist_eq_norm]
    exact h.2.1 a
  · intro b
    rw [abs_rel,← dist_zero_right]
    exact h.2.2 b
  · unfold embed
    rw [et,ey]

theorem mem_core (z : T i × T j) :
    z ∈ d.core w ↔ ∃ (t : ℝ) (X : E i) (Y : E j), d.source w X Y ∧ embed t X Y = z := by
  rcases z with ⟨x,y⟩
  constructor
  · intro h
    exact ⟨_,_,_,d.core_repr h⟩
  · rintro ⟨t,X,Y,a,e⟩
    rw [← e]
    exact d.source_core a t

theorem small_source (tr : ∑ a, X a = 0)
    (small : ∀ a, |X a| ≤ d.b/32) (later : ∀ b, |Y b| < w b) :
    d.source w X Y := by
  have hb := d.small.pos
  have m : d.b/32 ∈ Clipped.radii (turns X) := by
    refine ⟨by positivity,0,univ,?_,fun a _ => (turn_dist _).trans (small a)⟩
    rw [card_univ,Fintype.card_fin]
    omega
  exact ⟨tr,(csInf_le (Clipped.below _) m).trans_lt (by linarith only [hb]),
    fun a => (small a).trans_lt (by linarith only [hb]),later⟩

theorem later_jacobian (Y : E j) {b : Fin j → ℂ}
    (df : ∀ k, HasDerivAt (fun t : ℝ => d.laterFn k (t:UnitAddCircle)) (b k) (Y k)) :
    derivDet d.later (turns Y) = ∏ k, (1+b k) := by
  have e : matrix (fun k => d.later k ∘ turns) (pick (turns Y)) =
      Matrix.diagonal (fun k => 1+b k) := by
    ext k l
    let A : E j →L[ℝ] ℝ := ContinuousLinearMap.proj k
    have g : HasDerivAt (fun t : ℝ => d.laterFn k (t:UnitAddCircle)) (b k) (A Y) := df k
    have dg : HasFDerivAt (d.later k ∘ turns)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (b k)).comp A) Y :=
      g.hasFDerivAt.comp Y A.hasFDerivAt
    have q : Desc (d.later k ∘ turns) := fun _ _ h => congrArg (d.later k) h
    rw [matrix,Matrix.of_apply,q.der _ Y (picked _),dg.fderiv,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply,Complex.real_smul]
    simp only [A,ContinuousLinearMap.proj_apply,Matrix.one_apply,Matrix.diagonal_apply]
    by_cases h : k=l <;> simp [vec,h]
  rw [derivDet,e,Matrix.det_diagonal]

theorem local_jacobian (hr : r = i+j) (h : d.source w X Y) (t : ℝ)
    {a : Fin i → ℂ} {b : Fin j → ℂ} {ε : ℝ}
    (df : ∀ k, HasDerivAt (fun u : ℝ => d.topFn k (u:UnitAddCircle)) (a k) (X k))
    (dg : ∀ k, HasDerivAt (fun u : ℝ => d.laterFn k (u:UnitAddCircle)) (b k) (Y k))
    (small : ε ≤ 1/2) (cap : ∀ k, ‖a k‖ ≤ ε) :
    (d.contour hr).jac (embed t X Y) =
       (∏ k, (1+a k)) * (∏ k, (1+b k)) * correction (le_refl i) a ∧
       ‖correction (le_refl i) a - 1‖ ≤ 2*ε := by
  let W : E i := fun k => X k + t
  have hm : mean (le_refl i) W = t := by
    have hpos : (i:ℝ) ≠ 0 := by exact_mod_cast d.hi.ne'
    rw [mean_apply]
    change (i:ℝ)⁻¹ * (∑ k, (X k + t)) = t
    rw [sum_add_distrib,h.1,sum_const,zero_add,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hpos,one_mul]
  have off : offset (le_refl i) W = X := by
    funext k
    rw [offset,hm]
    exact add_sub_cancel_right (X k) t
  have interior : Interior (le_refl i) d.b W := by
    rw [Interior,off]
    exact ⟨h.2.1,h.2.2.1⟩
  have hdf : ∀ k, HasDerivAt (fun u : ℝ => d.topFn k (u:UnitAddCircle))
        (a k) (W k - mean (le_refl i) W) := by
    intro k
    rw [hm, show W k - t = X k from add_sub_cancel_right (X k) t]
    exact df k
  have nz (k) : 1+a k ≠ 0 := norm_pos_iff.mp
    (by linarith only [Mollify.away_zero ((cap k).trans small)])
  have topDet : derivDet d.top (turns W) = (∏ k, (1+a k)) * correction (le_refl i) a :=
    Mollify.local_jacobian (le_refl i) d.hi d.small interior hdf nz
  have ew : embed t X Y = (turns W,turns Y) := by
    unfold embed
    congr 1
  refine ⟨?_,Mollify.correction_close (le_refl i) d.hi small cap⟩
  rw [ew,d.jac_eq,topDet,d.later_jacobian Y dg]
  ring

#print axioms core_measurable
#print axioms core_sub_box
#print axioms source_centre
#print axioms core_trace
#print axioms mem_core
#print axioms small_source
#print axioms later_jacobian
#print axioms local_jacobian

end OPAC038.Torus.Iterated.Stage.ClippedProduct.Input
