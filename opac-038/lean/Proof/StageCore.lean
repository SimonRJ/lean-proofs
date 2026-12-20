import StageVolume

/-!
# Pulling the all-retained top slice back to real coordinates
The first label is eliminated. The other labels are the independent
entries of the trace-zero list. The translated cube disappears because
the retained angular differences are shorter than a half-turn.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Stage.Volume
open Compact.Slice Clipped ClippedProduct
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {d j : ℕ}

theorem small_domain {x : R d} {b : ℝ} (hb : b ≤ 1/16)
    (sm : ∀ k, |restorePair (0,x) k| ≤ b) : x ∈ domain d := by
  intro k _
  have l := abs_le.mp (sm k.succ)
  have m := abs_le.mp (sm 0)
  change -1/2 < differences d x k ∧ differences d x k ≤ -1/2 + 1
  rw [differences_restore]
  constructor <;> linarith only [hb,l.1,l.2,m.1,m.2]

theorem domain_measurable (d : ℕ) : MeasurableSet (domain d) :=
  (differences d).continuous_of_finiteDimensional.measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

theorem coe_injective {a b : ℝ}
    (ha : a ∈ Set.Ioc (-1/2:ℝ) (-1/2+1)) (hb : b ∈ Set.Ioc (-1/2:ℝ) (-1/2+1))
    (h : (a:UnitAddCircle) = (b:UnitAddCircle)) : a = b := by
  have eq : (⟨a,ha⟩ : Set.Ioc (-1/2:ℝ) (-1/2+1)) = ⟨b,hb⟩ :=
    (AddCircle.measurableEquivIoc 1 (-1/2)).symm.injective h
  exact congrArg Subtype.val eq

theorem relative_eq {x : R d} (hx : x ∈ domain d)
    {X : E d} (tr : ∑ k, X k = 0)
    {b : ℝ} (hb : b ≤ 1/16) (sm : ∀ k, |X k| < b)
    {t u : UnitAddCircle}
    (h : (fun a => turns X a + u) = centred x t) :
    X = restorePair (0,x) := by
  let Y := restorePair (0,x)
  have z (k : Fin d) : X k.succ - X 0 = Y k.succ - Y 0 := by
    have a : X k.succ - X 0 ∈ Set.Ioc (-1/2:ℝ) (-1/2+1) := by
      have l := abs_lt.mp (sm k.succ)
      have m := abs_lt.mp (sm 0)
      constructor <;> linarith only [l.1,l.2,m.1,m.2,hb]
    have c : Y k.succ - Y 0 ∈ Set.Ioc (-1/2:ℝ) (-1/2+1) := by
      rw [show Y k.succ - Y 0 = differences d x k from (differences_restore _ _).symm]
      exact hx k (Set.mem_univ _)
    apply coe_injective a c
    have q := congrArg (fun f : T (d+1) => f k.succ - f 0) h
    simp only [centred,turns,add_sub_add_right_eq_sub] at q
    rw [AddCircle.coe_sub,AddCircle.coe_sub]
    exact q
  have yy : (∑ a, Y a) = 0 := sum_restorePair (0,x)
  have all (k : Fin (d+1)) : X k - Y k = X 0 - Y 0 := by
    cases k using Fin.cases with
    | zero => rfl
    | succ k => linarith only [z k]
  have v : (∑ k, (X k - Y k)) = ∑ _ : Fin (d+1), (X 0 - Y 0) :=
    sum_congr rfl (fun k _ => all k)
  rw [sum_sub_distrib,tr,yy,sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  have p : X 0 - Y 0 = 0 :=
    (mul_eq_zero.mp v.symm).resolve_left (by positivity)
  exact funext (fun k => sub_eq_zero.mp ((all k).trans p))

variable (a : Input (d+1) j) (w : Fin j → ℝ) (y : T j)

def slice : Set (R d) := {x |
   rad (turns (restorePair (0,x))) < a.b/16 ∧
   (∀ k, |restorePair (0,x) k| < a.b) ∧ (∀ k, dist (y k) 0 < w k)}

theorem slice_subset : slice a w y ⊆ domain d :=
  fun _ h => small_domain a.small.small (fun k => (h.2.1 k).le)

theorem core_pullback {x : R d} (hx : x ∈ domain d) (t : UnitAddCircle) :
    (centred x t,y) ∈ a.core w ↔ x ∈ slice a w y := by
  constructor
  · intro h
    obtain ⟨u,X,Y,H,p⟩ := (a.mem_core _).mp h
    have v := relative_eq hx H.1 a.small.small H.2.2.1
      (u:=(u:UnitAddCircle)) (t:=t) (congrArg Prod.fst p)
    subst X
    exact ⟨H.2.1,H.2.2.1,h.2.2⟩
  · intro h
    obtain ⟨u,hu⟩ := lifts t
    have hs : a.source w (restorePair (0,x)) (fun k => rel (y k)) := by
      refine ⟨sum_restorePair (0,x),h.1,h.2.1,?_⟩
      intro k
      rw [abs_rel,← dist_zero_right]
      exact h.2.2 k
    have e := a.source_core hs u
    have ey : turns (fun k => rel (y k)) = y := funext (fun k => cast_rel (y k))
    unfold Input.embed at e
    rw [hu,ey] at e
    exact e

theorem slice_measurable : MeasurableSet (slice a w y) := by
  have m : Measurable (fun x : R d => (centred x 0,y)) := by
    have c : Continuous (fun x : R d => restorePair (0,x)) := by
      apply continuous_pi
      intro k
      cases k using Fin.cases with
      | zero => simp only [restorePair_zero];fun_prop
      | succ k => simp only [restorePair_succ];fun_prop
    have b : Continuous (fun x : R d => centred x 0) := by
      have e : (fun x : R d => centred x 0) = turns ∘ (fun x : R d => restorePair (0,x)) := by
        funext x k
        exact add_zero _
      rw [e]
      exact Mollify.turns_lip.continuous.comp c
    exact b.measurable.prodMk measurable_const
  have e : slice a w y = domain d ∩ (fun x => (centred x 0,y)) ⁻¹' a.core w := by
    ext x
    exact ⟨fun h => ⟨slice_subset a w y h,
      (core_pullback a w y (slice_subset a w y h) 0).mpr h⟩,
      fun h => (core_pullback a w y h.1 0).mp h.2⟩
  rw [e]
  exact (domain_measurable d).inter (m (a.core_measurable w))

theorem core_integral {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : T (d+1) → G} (h : Integrable F) :
    (∫ u in {u | (u,y) ∈ a.core w}, F u) =
      ((d:ℝ)+1) • ∫ x in slice a w y, ∫ t : UnitAddCircle, F (centred x t) := by
  have hs : MeasurableSet {u | (u,y) ∈ a.core w} :=
    (measurable_id.prodMk measurable_const) (a.core_measurable w)
  rw [← integral_indicator hs,integral_top (h.indicator hs)]
  congr 1
  let f := fun x : R d => ∫ t : UnitAddCircle, F (centred x t)
  refine Eq.trans (b:=∫ x in domain d, (slice a w y).indicator f x) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (domain_measurable d)] with x hx
    by_cases h' : x ∈ slice a w y
    · rw [Set.indicator_of_mem h']
      apply integral_congr_ae
      filter_upwards with t
      have m : centred x t ∈ {u | (u,y) ∈ a.core w} := (core_pullback a w y hx t).mpr h'
      rw [Set.indicator_of_mem m]
    · rw [Set.indicator_of_not_mem h']
      have eq : (fun t : UnitAddCircle =>
          {u | (u,y) ∈ a.core w}.indicator F (centred x t)) = fun _ => 0 := by
        funext t
        have m : centred x t ∉ {u | (u,y) ∈ a.core w} := mt (core_pullback a w y hx t).mp h'
        rw [Set.indicator_of_not_mem m]
      rw [eq]
      simp
  · rw [integral_indicator (slice_measurable a w y),
      Measure.restrict_restrict (slice_measurable a w y),
      Set.inter_eq_self_of_subset_left (slice_subset a w y)]

#print axioms relative_eq
#print axioms core_pullback
#print axioms slice_measurable
#print axioms core_integral

end OPAC038.Torus.Iterated.Stage.Volume
