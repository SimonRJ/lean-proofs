import OutsideVolume

/-!
# Actual compact integrals on slices and ordinary blocks

The first-block trace is minus the sum of clipped values of the deleted
coordinates. This trace is allowed to move inside the weighted integral.
-/


noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Compact Compact.Slice

variable {a : Sample} {w v A B : ℝ}
variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure Y} {ν : Measure Z} {F : Y → ℝ} {G : Z → ℝ}


variable {d k p m : ℕ} {R t s : ℝ}

abbrev Vector (k : ℕ) := Fin k → ℝ

def ordinary (k p m : ℕ) (R t : ℝ) (x : Vector p) :=
  Slice.weight k x * exp (t*(padded k m R x)^2)

def boxMass (k : ℕ) (R : ℝ) :=
  ∫ x in cube k (R/64), Slice.weight k x

def sliceMass (k : ℕ) (R : ℝ) :=
  ∫ v in sectionBox (k-1) (R/32), Slice.weight k (restorePair (0,v))

def slice (k d m : ℕ) (R t s : ℝ) (x : Vector d) :=
  exp (s^2/2) * (level d s R).indicator
    (fun v => ordinary k (d+1) m R t (restorePair (s,v))) x

theorem ordinary_nn (k p m : ℕ) (R t : ℝ) (x : Vector p) :
    0 ≤ ordinary k p m R t x :=
  mul_nonneg (Slice.weight_nonneg _ _) (exp_pos _).le

theorem slice_nn (k d m : ℕ) (R t s : ℝ) (x : Vector d) :
    0 ≤ slice k d m R t s x := by
  refine mul_nonneg (exp_pos _).le ?_
  by_cases h : x ∈ level d s R
  · rw [Set.indicator_of_mem h]; exact ordinary_nn _ _ _ _ _ _
  · rw [Set.indicator_of_not_mem h]

/-- The indicator of the moving domain is measurable jointly in trace
and free slice coordinates. -/
theorem slice_measurable (hk : 1 ≤ k) (hr : 1 ≤ R) (d m : ℕ) (t : ℝ) :
    Measurable (fun z : ℝ × Vector d => slice k d m R t z.1 z.2) := by
  have v := (restorePair_preserving d).measurable
  have reg := (cube_compact (d+1) R).measurableSet.preimage v
  have c : Continuous (ordinary k (d+1) m R t) :=
    (Slice.weight_cont k).mul (continuous_const.mul ((padded_cont hk hr d m).pow 2)).rexp
  have eq : (fun z : ℝ × Vector d => slice k d m R t z.1 z.2) =
      fun z => exp (z.1^2/2) * (restorePair ⁻¹' cube (d+1) R).indicator
        (ordinary k (d+1) m R t ∘ restorePair) z := by
    funext z
    by_cases hz : restorePair z ∈ cube (d+1) R
    · rw [slice,Set.indicator_of_mem (show z.2 ∈ level d z.1 R from hz),
        Set.indicator_of_mem (show z ∈ restorePair ⁻¹' cube (d+1) R from hz)]
      rfl
    · rw [slice,Set.indicator_of_not_mem (show z.2 ∉ level d z.1 R from hz),
        Set.indicator_of_not_mem (show z ∉ restorePair ⁻¹' cube (d+1) R from hz)]
  rw [eq]
  exact ((measurable_fst.pow_const 2).div_const 2).exp.mul ((c.measurable.comp v).indicator reg)

theorem box_control (hk : k ∈ a.fittedPlan.ks)
    (eq : p+m = k) (pos : 1 ≤ m) (big : 10^6 ≤ R) (lo : 0 ≤ t) (hi : t ≤ 1/2304) :
    Control a ((k:ℝ)*m) (boxMass k R)
      (volume.restrict (cube p R)) (ordinary k p m R t) := by
  have h := deleted_box (by omega : 1 ≤ k) eq (by linarith : 1 ≤ R) lo hi
  exact ⟨ordinary_nn _ _ _ _ _,h.1,_,.box hk eq pos big lo hi,le_rfl⟩

abbrev top (a : Sample) := Saddle.startBlock a.M

theorem slice_control (eq : d+1+m = top a) (pos : 1 ≤ m)
    (near : 9*top a ≤ 10*(d+1)) (big : 10^6 ≤ R) (hs : |s| ≤ R*m)
    (lo : 0 ≤ t) (hi : t ≤ 1/2304) :
    Control a ((top a:ℝ)*m) (sliceMass (top a) R) volume (slice (top a) d m R t s) := by
  have h := deleted_slice eq near (by linarith : 1 ≤ R) hs lo hi
  have ms := (level_compact d s R).measurableSet
  have hfin : Integrable ((level d s R).indicator
      (fun v => ordinary (top a) (d+1) m R t (restorePair (s,v)))) :=
    h.1.integrable_indicator ms
  refine ⟨slice_nn _ _ _ _ _ _,hfin.const_mul _,_,.trace eq pos near big hs lo hi,?_⟩
  unfold slice
  rw [integral_const_mul,integral_indicator ms]
  exact le_rfl

/-- Averaging the actual constrained Vandermonde integrand. In particular
no exterior integral, nor its integrability, is supplied as an input. -/
theorem moving_slice [IsProbabilityMeasure μ] (g : Y → ℝ)
    (hg : Measurable g) (cap : ∀ᵐ y ∂μ, |g y| ≤ R*m)
    (eq : d+1+m = top a) (pos : 1 ≤ m)
    (near : 9*top a ≤ 10*(d+1)) (big : 10^6 ≤ R)
    (lo : 0 ≤ t) (hi : t ≤ 1/2304) :
    Control a ((top a:ℝ)*m) (sliceMass (top a) R) (μ.prod volume)
      (fun y : Y × Vector d => slice (top a) d m R t (g y.1) y.2) := by
  have hp : 1 ≤ top a := by omega
  have m0 := slice_measurable hp (by linarith : 1 ≤ R) d m t
  have h := m0.comp ((hg.comp (measurable_fst (β := Vector d))).prodMk measurable_snd)
  refine Control.average h.aestronglyMeasurable (fun _ => slice_nn _ _ _ _ _ _ _) ?_
  filter_upwards [cap] with y hy
  exact slice_control eq pos near big hy lo hi

def deletedTrace (u : Fin m → Y → ℝ) (y : Y) := -∑ i, u i y

theorem clipped_slice [IsProbabilityMeasure μ] (u : Fin m → Y → ℝ)
    (hu : ∀ i, Measurable (u i)) (cap : ∀ i y, |u i y| ≤ R)
    (eq : d+1+m = top a) (pos : 1 ≤ m)
    (near : 9*top a ≤ 10*(d+1)) (big : 10^6 ≤ R)
    (lo : 0 ≤ t) (hi : t ≤ 1/2304) :
    Control a ((top a:ℝ)*m) (sliceMass (top a) R) (μ.prod volume)
      (fun y : Y × Vector d => slice (top a) d m R t (deletedTrace u y.1) y.2) := by
  refine moving_slice (deletedTrace u) ?_ ?_ eq pos near big lo hi
  · exact (Finset.measurable_sum univ (fun i _ => hu i)).neg
  · filter_upwards with y
    rw [deletedTrace,abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => cap i y)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using e


/-- Product of independent compact integrals. Every factor may itself
be a trace mixture on a different parameter space. -/
theorem family {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, MeasurableSpace (E i)]
    (πm : (i : ι) → Measure (E i)) [∀ i, SigmaFinite (πm i)]
    (H : (i : ι) → E i → ℝ) {c α : ι → ℝ}
    (h : ∀ i, Control a (c i) (α i) (πm i) (H i)) :
    Control a (∑ i, c i) (∏ i, α i) (Measure.pi πm) (fun x => ∏ i, H i (x i)) := by
  classical
  letI : ∀ i, MeasureSpace (E i) := fun i => {volume := πm i}
  letI : ∀ i, SigmaFinite (volume : Measure (E i)) :=
    fun i => inferInstanceAs (SigmaFinite (πm i))
  have fi : ∀ i, Integrable (H i) := fun i => (h i).finite
  have all (s : Finset ι) : ∃ D, CompactComparison a (∑ i ∈ s, c i) D (∏ i ∈ s, α i) ∧
      (∏ i ∈ s, ∫ y, H i y) ≤ D := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty,prod_empty,prod_empty]
      exact ⟨_,.common zero_le_one,le_rfl⟩
    | @insert i t hi ih =>
      obtain ⟨U,u,hu⟩ := ih
      obtain ⟨V,v,hv⟩ := (h i).comparison
      rw [sum_insert hi,prod_insert hi,prod_insert hi]
      exact ⟨_, v.product u, mul_le_mul hv hu
        (prod_nonneg fun j _ => integral_nonneg (h j).nn) v.estimate.1⟩
  obtain ⟨D,b,z⟩ := all univ
  refine ⟨fun x => prod_nonneg fun i _ => (h i).nn _,Integrable.fintype_prod_dep fi,D,b,?_⟩
  exact (integral_fintype_prod_eq_prod ι H).trans_le z

def removed (J : Deleted a) (i : Fin (blocks a)) : ℕ := (J.filter fun j => j.1 = i).card

theorem price_eq (J : Deleted a) :
    Iterated.price (a:=a) J = ∑ i : Fin (blocks a), ((a.fittedPlan.ks.get i:ℝ) * removed (a:=a) J i) := by
  unfold Iterated.price
  rw [← sum_fiberwise J (fun j => j.1)]
  apply sum_congr rfl
  intro i _
  have k : (∑ j ∈ J.filter (fun j => j.1 = i), (Labels.size a.fittedPlan.ks j : ℝ)) =
      ∑ _j ∈ J.filter (fun j => j.1 = i), (a.fittedPlan.ks.get i : ℝ) := by
    apply sum_congr rfl
    intro j hj
    rw [Labels.size,(mem_filter.mp hj).2]
  rw [k,sum_const,nsmul_eq_mul,mul_comm]
  rfl

#print axioms Control.average
#print axioms Control.dominate_map
#print axioms box_control
#print axioms slice_control
#print axioms moving_slice
#print axioms clipped_slice
#print axioms family
#print axioms price_eq
end OPAC038.Torus.Iterated.Fitted.Outside
