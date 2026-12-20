import QuantExteriorProduct

/-! Reindex the retained Vandermonde without choosing any ordering
    of the surviving labels. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside.ExteriorProduct
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {n m p : ℕ}

theorem delta_empty (x : Fin n → ℝ) : deltaSq ∅ x = Compact.Powers.delta x ^ 2 := by
  rw [deltaSq, ← upper_prod, Compact.Powers.delta, ← Finset.prod_pow]
  refine prod_congr rfl (fun i _ => ?_)
  have h : Ioi i = univ.filter (fun j => i < j) := by ext j; simp
  rw [← Finset.prod_pow,h,prod_filter]
  refine prod_congr rfl (fun j _ => ?_)
  rcases lt_trichotomy i j with hij|rfl|hji
  · simp [upper,sep,hij,hij.ne,hij.ne.symm,abs_sub_comm (x i) (x j),← sq,sq_abs]
  · simp [upper,sep]
  · simp [upper,not_lt.mpr hji.le,ne_of_gt hji]

def sqMass (B : Finset (Fin n)) (x : Fin n → ℝ) :=
  ∑ i, if i ∈ B then 0 else (x i)^2

def reduced (B : Finset (Fin n)) (x : Fin n → ℝ) :=
  Real.exp (-(n:ℝ)*sqMass B x/2) * deltaSq B x

theorem unchanged {B : Finset (Fin n)} {x : Fin n → ℝ} {y : Fin p → ℝ}
    (e : Fin p ≃ Fin n) (hb : ∀ i, i ∉ B) (he : ∀ i, x (e i) = y i) :
    reduced B x = Compact.Slice.weight p y := by
  have hn : n = p := by simpa using Fintype.card_congr e.symm
  rw [reduced,Compact.Slice.weight,← delta_empty]
  have es : sqMass B x = ∑ i, (y i)^2 := by
    rw [sqMass, ← e.sum_comp (fun i => if i ∈ B then (0:ℝ) else (x i)^2)]
    simp only [hb,he,if_false]
  rw [es,show (n:ℝ) = p by exact_mod_cast hn]
  congr 1
  rw [deltaSq,deltaSq, ← e.prod_comp]
  apply prod_congr rfl
  intro i _
  rw [← e.prod_comp]
  simp [sep,e.injective.eq_iff,hb,he]

theorem changed {B : Finset (Fin n)} {x : Fin n → ℝ} {y : Fin p → ℝ}
    (e : Fin p ⊕ Fin m ≃ Fin n)
    (keep : ∀ i, e (.inl i) ∉ B)
    (gone : ∀ j, e (.inr j) ∈ B)
    (he : ∀ i, x (e (.inl i)) = y i) :
    reduced B x = Compact.Slice.weight n y := by
  rw [reduced,Compact.Slice.weight,← delta_empty]
  have es : sqMass B x = ∑ i, (y i)^2 := by
    rw [sqMass, ← e.sum_comp (fun i => if i ∈ B then (0:ℝ) else (x i)^2), Fintype.sum_sum_type]
    simp [keep,gone,he]
  rw [es]
  congr 1
  rw [deltaSq,deltaSq, ← e.prod_comp,Fintype.prod_sum_type]
  have one (j : Fin m) : (∏ v, sep B x (e (.inr j)) v) = 1 := by simp [sep,gone]
  simp only [one,prod_const_one,mul_one]
  apply prod_congr rfl
  intro i _
  rw [← e.prod_comp,Fintype.prod_sum_type]
  simp [sep,e.injective.eq_iff,keep,gone,he]

variable {a : Sample} (g : Geometry a) (x : Circles a)

def keptWeight (i : Index a) :=
  reduced (deletedIn a (g.deleted x) i) (g.scaledEntry x i)

theorem del_none (i : Index a) (h : removed (a:=a) (g.deleted x) i = 0) :
    ∀ u, u ∉ deletedIn a (g.deleted x) i := by
  have card : (deletedIn a (g.deleted x) i).card = removed (a:=a) (g.deleted x) i := by
    rw [← card_deleted,Fintype.card_subtype]
    rfl
  rw [card_eq_zero.mp (card.trans h)]
  simp

theorem by_split (i : Index a) (h : p + removed (a:=a) (g.deleted x) i = a.fittedPlan.ks.get i)
    (y : Fin p → ℝ) (hy : ∀ j, g.scaledEntry x i
      ((splitLabels (a:=a) (g.deleted x) i h).symm (.inl j)) = y j) :
    keptWeight g x i = Compact.Slice.weight (a.fittedPlan.ks.get i) y := by
  apply changed (splitLabels (a:=a) (g.deleted x) i h).symm _ _ hy
  · intro k hk
    exact splitLabels_kept (a:=a) (g.deleted x) i h k (mem_filter.mp hk).2
  · intro k
    exact mem_filter.mpr ⟨mem_univ _,splitLabels_gone (a:=a) (g.deleted x) i h k⟩

theorem later (i : Fin a.tail.length) :
    keptWeight g x i.succ = (g.laterData x i).W := by
  unfold Geometry.laterData
  dsimp only
  split
  · rename_i hz
    have ne : i.succ ≠ first a := Fin.succ_ne_zero _
    simp only [RetainedTerm.full,blockWeight,if_neg ne]
    apply unchanged (finCongr (suffix_size a i)) (del_none g x i.succ hz)
    intro j
    rw [Geometry.scaledEntry,Fin.cons_succ]
    rfl
  · let k := laterDim a i - removed (a:=a) (g.deleted x) i.succ
    let h := kept_eq (a:=a) (g.deleted x) i
    let e := splitLater (a:=a) (g.deleted x) i h
    let y : Fin k → ℝ := fun j => Clipped.rel (x i.succ (e.symm (.inl j))) / g.s i
    change keptWeight g x i.succ = Compact.Slice.weight (laterDim a i) y
    have e' : laterDim a i = a.fittedPlan.ks.get i.succ := suffix_size a i
    rw [e']
    apply by_split g x i.succ (h.trans e') y
    intro j
    rw [Geometry.scaledEntry, Fin.cons_succ]
    rfl

theorem top_full (h : removed (a:=a) (g.deleted x) (first a) = 0) :
    keptWeight g x (first a) =
      (RetainedTerm.full a g.L (first a)
        (fun j => g.D.relative (x (first a)) j.succ / g.t)).W := by
  have ht := g.top_present x h
  have hp : (x (first a),0) ∈ g.D.core (fun _ => 1) := by
    refine ⟨ht.1,ht.2,?_⟩
    intro b; simp
  have tr := g.D.core_trace hp
  rw [Fin.sum_univ_succ] at tr
  simp only [RetainedTerm.full,blockWeight,if_pos rfl]
  apply unchanged (finCongr (dim_top a)) (del_none g x (first a) h)
  intro j
  change g.D.relative (x (first a)) j / g.t =
      restorePair (0,fun k => g.D.relative (x (first a)) k.succ / g.t) j
  cases j using Fin.cases with
  | zero =>
    rw [restorePair_zero]
    dsimp only
    rw [← sum_div,zero_div,zero_sub,← neg_div]
    congr 1
    exact eq_neg_of_add_eq_zero_left tr
  | succ j => simp

theorem top_weight : keptWeight g x (first a) = (g.firstData x).W := by
  unfold Geometry.firstData
  dsimp only
  split
  · exact top_full g x ‹_›
  · split
    · rename_i hz
      have e : 0 + removed (a:=a) (g.deleted x) (first a) = top a := by rw [zero_add,hz]
      change keptWeight g x (first a) = Compact.Slice.weight (topDim a+1) (0 : Vector 0)
      rw [dim_top]
      apply by_split g x (first a) e (0 : Vector 0)
      intro j
      exact Fin.elim0 j
    · rename_i ne
      have hp := partial_top_valid g.D g.radii (pack a x) (J:=g.deleted x) rfl ne
      dsimp only at hp
      rw [dif_pos hp]
      let y := topVector g.D (splitTop (a:=a) (g.deleted x) hp.1) g.t (x (first a))
      change keptWeight g x (first a) = Compact.Slice.weight (topDim a+1) y
      rw [dim_top]
      exact by_split g x (first a) hp.1 y (fun _ => rfl)

theorem records_weight (i : Index a) : keptWeight g x i = (g.records x i).W := by
  induction i using Fin.cases with
  | zero => exact top_weight g x
  | succ i => exact later g x i

def gaussianCost :=
  ∑ i, (a.fittedPlan.ks.get i:ℝ) * sqMass (deletedIn a (g.deleted x) i) (g.scaledEntry x i) / 2

theorem Wret_identity :
    g.Wret x = Real.exp (-(gaussianCost g x)) * deltaProduct g x := by
  rw [Geometry.Wret,gaussianCost,← sum_neg_distrib,Real.exp_sum,deltaProduct,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← records_weight,keptWeight,reduced,neg_mul,neg_div]

#print axioms delta_empty
#print axioms changed
#print axioms records_weight
#print axioms Wret_identity
end OPAC038.Torus.Iterated.Fitted.Outside.ExteriorProduct

