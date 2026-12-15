import OutsideCells

/-! Exact reindexing of the two-stage torus by physical block, before
estimating any density. No assumption on independence of the selected
sets, or of the density itself, is needed. -/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

section
variable {m j : ℕ} (k : Fin m → ℕ)
def angularFlat (e : Fin j ≃ Key k) : ((i : Fin m) → T (k i)) ≃ᵐ (Fin j → UnitAddCircle) where
  toFun x b := x (e b).1 (e b).2
  invFun y i h := y (e.symm ⟨i,h⟩)
  left_inv x := by
    funext i h
    change (fun b : Key k => x b.1 b.2) (e (e.symm ⟨i,h⟩)) = _
    rw [e.apply_symm_apply]
  right_inv y := by funext b; simp
  measurable_toFun := by
    change Measurable (fun x : ((i : Fin m) → T (k i)) => fun b : Fin j => x (e b).1 (e b).2)
    fun_prop
  measurable_invFun := by
    change Measurable (fun y : Fin j → UnitAddCircle => fun (i : Fin m) (h : Fin (k i)) => y (e.symm ⟨i,h⟩))
    fun_prop

theorem angularFlat_volume (e : Fin j ≃ Key k) : MeasurePreserving (angularFlat k e) := by
  refine ⟨(angularFlat k e).measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  let v := fun (i : Fin m) (a : Fin (k i)) => s (e.symm ⟨i,a⟩)
  have h : (angularFlat k e) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (v i)) := by
    ext x
    constructor
    · intro u i _ a _
      have p := u (e.symm ⟨i,a⟩) (Set.mem_univ _)
      change (fun b : Key k => x b.1 b.2) (e (e.symm ⟨i,a⟩)) ∈ s (e.symm ⟨i,a⟩) at p
      rw [e.apply_symm_apply] at p
      exact p
    · intro u b _
      have p := u (e b).1 (Set.mem_univ _) (e b).2 (Set.mem_univ _)
      change x (e b).1 (e b).2 ∈ s (e.symm (e b)) at p
      rw [e.symm_apply_apply] at p
      exact p
  rw [Measure.map_apply (angularFlat k e).measurable (MeasurableSet.univ_pi hs),h,volume_pi_pi]
  simp_rw [volume_pi_pi]
  have p := e.symm.prod_comp (fun b => volume (s b))
  rw [Fintype.prod_sigma] at p
  exact p


end

abbrev Index (a : Sample) := Fin (blocks a)
def width (a : Sample) : Index a → ℕ :=
  Fin.cons (topDim a+1) (laterDim a)
abbrev Circles (a : Sample) := (i : Index a) → T (width a i)

variable (a : Sample)
theorem width_eq (i : Index a) : width a i = a.fittedPlan.ks.get i := by
  induction i using Fin.cases with
  | zero => exact dim_top a
  | succ i => exact suffix_size a i

def breakAngles : Circles a ≃ᵐ (T (topDim a+1) × ((i : Fin a.tail.length) → T (laterDim a i))) :=
  MeasurableEquiv.piFinSuccAbove (fun i : Fin (a.tail.length+1) => T (width a i)) 0

theorem break_preserving : MeasurePreserving (breakAngles a) :=
  volume_preserving_piFinSuccAbove (fun i : Fin (a.tail.length+1) => T (width a i)) 0

def pack : Circles a ≃ᵐ Space a :=
  (breakAngles a).trans ((MeasurableEquiv.refl _).prodCongr (angularFlat (laterDim a) (byBlock a)))

theorem pack_preserving : MeasurePreserving (pack a) :=
  ((MeasurePreserving.id (volume : Measure (T (topDim a + 1)))).prod
    (angularFlat_volume (laterDim a) (byBlock a))).comp (break_preserving a)

theorem pack_apply (x : Circles a) :
    pack a x = (x (first a),fun b => x (byBlock a b).1.succ (byBlock a b).2) := by
  have h : breakAngles a x = (x (first a),fun i : Fin a.tail.length => x i.succ) := by
    simp [breakAngles,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,Fin.zero_succAbove]
    rfl
  change ((breakAngles a x).1,angularFlat _ _ (breakAngles a x).2) = _
  rw [h]
  rfl


variable {a}
abbrev Marginal (a : Sample) := (i : Index a) → T (width a i) → ℝ
def fee (a : Sample) (J : Deleted a) (i : Index a) :=
  ((a.fittedPlan.ks.get i : ℝ) * removed (a:=a) J i)

structure Certified (a : Sample) (S : Set (Coord a (first a))) (R : ℝ)
    (J : Deleted a) (i : Index a) (H : T (width a i) → ℝ) : Prop where
  nn : ∀ y, 0 ≤ H y
  finite : Integrable H
  bound : (∫ y, H y) ≤ exp (4 * fee a J i) * (180 * original a S R i)

variable {S : Set (Coord a (first a))} {R c : ℝ} {J : Deleted a}
variable {H : Marginal a}

theorem product_estimate (b : ∀ i, Certified a S R J i (H i)) :
    (∫ x : Circles a, ∏ i, H i (x i)) ≤
      exp (4 * Iterated.price (a:=a) J) * (180^(blocks a) * partitionProduct a S R) := by
  rw [integral_fintype_prod_eq_prod (Index a) H]
  have p (i) : 0 ≤ ∫ y, H i y := integral_nonneg (b i).nn
  refine (prod_le_prod (fun i _ => p i) (fun i _ => (b i).bound)).trans_eq ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← Real.exp_sum,← Finset.mul_sum,price_eq]
  rfl

def charge (a : Sample) (J : Deleted a) (c : ℝ) (H : Marginal a) (x : Circles a) :=
  exp (-(11/2)*Iterated.price (a:=a) J) * c * ∏ i, H i (x i)

theorem charge_estimate (hj : J ∈ Labels.choices (NameAt a)) (hc : 0 ≤ c)
    (b : ∀ i, Certified a S R J i (H i)) :
    (∫ x, charge a J c H x) ≤ Labels.penalty (Labels.size a.fittedPlan.ks) J *
      (c * partitionProduct a S R) := by
  have p : 0 ≤ partitionProduct a S R :=
    prod_nonneg (fun i _ => integral_nonneg (fun y => by
      unfold blockWeight
      split <;> exact Compact.Slice.weight_nonneg _ _))
  unfold charge
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (product_estimate b) (by positivity :
    0 ≤ exp (-(11/2)*Iterated.price (a:=a) J) * c)).trans
  let w := Iterated.price (a:=a) J
  change exp (-(11/2)*w)*c*(exp (4*w)*(180^(blocks a)*partitionProduct a S R)) ≤
    exp (-w) * _
  have t : exp (-(11/2)*w)*exp (4*w)*180^(blocks a) ≤ exp (-w) := by
    rw [← exp_add, show -(11/2)*w+4*w = -2*w+w/2 by ring, exp_add,mul_assoc]
    apply (mul_le_mul_of_nonneg_left (moment_overhead hj) (exp_pos _).le).trans_eq
    rw [← exp_add, show -2*w + w = -w by ring]
  convert mul_le_mul_of_nonneg_right t (mul_nonneg hc p) using 1
  ring

/-- Estimate the exterior without assuming a covering, a change of
variables, integrability of a cell majorant, or any tail integral. -/
theorem angular_tail (D : Angles a) (w : Fin (tail a) → ℝ) (hc : 0 ≤ c)
    {F : Space a → ℂ} (hf : Integrable F) (W : Deleted a → Marginal a)
    (good : ∀ J ∈ Labels.choices (NameAt a), ∀ i, Certified a S R J i (W J i))
    (loss : ∀ᵐ x : Circles a, pack a x ∈ (D.core w)ᶜ →
      let J := pickedSet D w (pack a x)
      ‖F (pack a x)‖ ≤ charge a J c (W J) x) :
    (∫ z in (D.core w)ᶜ, ‖F z‖) ≤ 2/(a.M:ℝ)^2 * (c * partitionProduct a S R) := by
  let s := Labels.choices (NameAt a)
  let V (J : Deleted a) := charge a J c (W J)
  have hi (J) (hj : J ∈ s) : Integrable (V J) :=
    (Integrable.fintype_prod_dep (fun i => (good J hj i).finite)).const_mul _
  have pos (x) (J) (hj : J ∈ s) : 0 ≤ V J x :=
    mul_nonneg (mul_nonneg (exp_pos _).le hc)
      (prod_nonneg fun i _ => (good J hj i).nn _)
  have p : 0 ≤ partitionProduct a S R :=
    prod_nonneg (fun i _ => integral_nonneg (fun y => by
      unfold blockWeight
      split <;> exact Compact.Slice.weight_nonneg _ _))
  let g := (D.core w)ᶜ.indicator (fun z => ‖F z‖)
  have ig : Integrable g := hf.norm.indicator (D.core_measurable _).compl
  have mp := pack_preserving a
  rw [← integral_indicator (D.core_measurable _).compl,← mp.integral_comp' g]
  suffices t : (∫ x, g (pack a x)) ≤ ∫ x, ∑ J ∈ s, V J x by
    rw [integral_finset_sum _ hi] at t
    refine t.trans ((sum_le_sum (fun J hj => charge_estimate hj hc (good J hj))).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (Labels.fitted_total a.h a.S.toSampling a.g
      (Tilt.Saddle.analyticHeights a.h a.S.toSampling a.g)) (mul_nonneg hc p)
  apply integral_mono_ae ((mp.integrable_comp ig.aestronglyMeasurable).mpr ig)
    (integrable_finset_sum s hi)
  filter_upwards [loss] with x hx
  change g (pack a x) ≤ _
  by_cases h : pack a x ∈ (D.core w)ᶜ
  · unfold g
    rw [Set.indicator_of_mem h]
    obtain ⟨J,⟨hj,hJ⟩,_⟩ := (cell_cover D w _).mp h
    change pickedSet D w (pack a x) = J at hJ
    subst J
    exact (hx h).trans (single_le_sum (pos x) hj)
  · unfold g
    rw [Set.indicator_of_not_mem h]
    exact sum_nonneg (pos x)
#print axioms pack_preserving
#print axioms angular_tail

end OPAC038.Torus.Iterated.Fitted.Outside

