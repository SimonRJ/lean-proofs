import OutsideCells

/-!
# Deleting coordinates block by block
The labels are the actual positions in the row. A partition of each
block into retained and deleted labels supplies exactly the permutations
used by the angular changes of variables, with no multiplicities.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Clipped Spin
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {p : ℕ}

section Cardinalities
variable (J : Deleted a) (i : Fin (blocks a))

theorem card_deleted : Fintype.card {x : Fin (a.fittedPlan.ks.get i) //
    (⟨i,x⟩ : NameAt a) ∈ J} = removed (a:=a) J i := by
  rw [Fintype.card_subtype,removed]
  apply card_bij (fun x _ => ⟨i,x⟩)
  · intro b hb
    exact mem_filter.mpr ⟨(mem_filter.mp hb).2,rfl⟩
  · intro b _ c _ e
    exact eq_of_heq (Sigma.mk.inj e).2
  · rintro ⟨j,b⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    change j = i at e
    subst j
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩

theorem removed_le : removed (a:=a) J i ≤ a.fittedPlan.ks.get i := by
  rw [← card_deleted,Fintype.card_subtype]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem card_retained (hp : p + removed (a:=a) J i = a.fittedPlan.ks.get i) :
    Fintype.card {x : Fin (a.fittedPlan.ks.get i) // (⟨i,x⟩ : NameAt a) ∉ J} = p := by
  rw [Fintype.card_subtype_compl,card_deleted,Fintype.card_fin]
  omega

def splitLabels (hp : p + removed (a:=a) J i = a.fittedPlan.ks.get i) :
    Fin (a.fittedPlan.ks.get i) ≃ Fin p ⊕ Fin (removed (a:=a) J i) :=
  ((Equiv.sumCompl (fun x => (⟨i,x⟩ : NameAt a) ∈ J)).symm.trans
    (Equiv.sumComm ..)).trans (Equiv.sumCongr
      (Fintype.equivFinOfCardEq (card_retained (a:=a) J i hp))
      (Fintype.equivFinOfCardEq (card_deleted (a:=a) J i)))

theorem splitLabels_kept (hp : p + removed (a:=a) J i = a.fittedPlan.ks.get i) (u : Fin p) :
    (⟨i, (splitLabels (a:=a) J i hp).symm (.inl u)⟩ : NameAt a) ∉ J :=
  ((Fintype.equivFinOfCardEq (card_retained (a:=a) J i hp)).symm u).property

theorem splitLabels_gone (hp : p + removed (a:=a) J i = a.fittedPlan.ks.get i)
    (v : Fin (removed (a:=a) J i)) :
    (⟨i, (splitLabels (a:=a) J i hp).symm (.inr v)⟩ : NameAt a) ∈ J :=
  ((Fintype.equivFinOfCardEq (card_deleted (a:=a) J i)).symm v).property

theorem splitLabels_iff (hp : p + removed (a:=a) J i = a.fittedPlan.ks.get i)
    (x : Fin (a.fittedPlan.ks.get i)) :
    ((⟨i,x⟩ : NameAt a) ∉ J) ↔ ∃ u, splitLabels (a:=a) J i hp x = .inl u := by
  let e := splitLabels (a:=a) J i hp
  constructor
  · intro h
    cases he : e x with
    | inl u => exact ⟨u,rfl⟩
    | inr v =>
      have g := splitLabels_gone (a:=a) J i hp v
      change (⟨i, e.symm (.inr v)⟩ : NameAt a) ∈ J at g
      rw [← he,e.symm_apply_apply] at g
      exact False.elim (h g)
  · rintro ⟨u,hu⟩
    have g := splitLabels_kept (a:=a) J i hp u
    rwa [← hu, Equiv.symm_apply_apply] at g

end Cardinalities

section Labels

def suffixIndex (a : Sample) (i : Fin a.tail.length) (v : Fin (a.tail.get i)) : Fin (tail a) :=
  (byBlock a).symm ⟨i, Fin.cast (suffix_size a i).symm v⟩

def encodeSuffix (a : Sample) (b : Key (laterDim a)) : NameAt a :=
  ⟨b.1.succ, Fin.cast (suffix_size a _) b.2⟩

theorem lateKey_index (i : Fin a.tail.length) (v : Fin (a.tail.get i)) :
    lateKey a (suffixIndex a i v) = (⟨i.succ,v⟩ : NameAt a) := by
  change encodeSuffix a (byBlock a ((byBlock a).symm ⟨i, Fin.cast (suffix_size a i).symm v⟩)) = _
  rw [Equiv.apply_symm_apply]
  exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))

theorem topKey_injective : Function.Injective (topKey a) := by
  intro x y h
  exact Fin.cast_injective (dim_top a) (eq_of_heq (Sigma.mk.inj h).2)

theorem encodeSuffix_injective : Function.Injective (encodeSuffix a) := by
  rintro ⟨i,v⟩ ⟨j,w⟩ h
  obtain rfl : i = j := Fin.succ_inj.mp (Sigma.mk.inj h).1
  have q : v = w := Fin.cast_injective (suffix_size a i) (eq_of_heq (Sigma.mk.inj h).2)
  rw [q]

theorem lateKey_injective : Function.Injective (lateKey a) :=
  (encodeSuffix_injective (a:=a)).comp (byBlock a).injective

theorem late_ne_top (x : Fin (tail a)) (y : Fin (topDim a + 1)) : lateKey a x ≠ topKey a y :=
  fun e => Fin.succ_ne_zero _ (Sigma.mk.inj e).1

/-- A coordinate in the torus corresponds to exactly one deletion label. -/
def allLabels (a : Sample) : Fin (topDim a + 1) ⊕ Fin (tail a) ≃ NameAt a := by
  refine Equiv.ofBijective (Sum.elim (topKey a) (lateKey a)) ⟨?_,?_⟩
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (topKey_injective h)
    · exact False.elim (late_ne_top y x h.symm)
    · exact False.elim (late_ne_top x y h)
    · exact congrArg Sum.inr (lateKey_injective h)
  · rintro ⟨i,v⟩
    change Fin (a.tail.length + 1) at i
    cases i using Fin.cases with
    | zero =>
      refine ⟨Sum.inl (Fin.cast (dim_top a).symm v),?_⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    | succ i => exact ⟨Sum.inr (suffixIndex a i v),lateKey_index i v⟩

end Labels

variable (D : Angles a) (w : Fin (tail a) → ℝ) (z : Space a)

theorem topKey_iff (x : Fin (topDim a + 1)) :
    topKey a x ∈ pickedSet D w z ↔ x ∈ topMiss D z := by
  rw [pickedSet,mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨y,hy,eq⟩ := mem_image.mp h
      rwa [topKey_injective eq] at hy
    · obtain ⟨y,_,eq⟩ := mem_image.mp h
      exact False.elim (late_ne_top y x eq)
  · exact fun h => .inl (mem_image_of_mem _ h)

theorem lateKey_iff (x : Fin (tail a)) :
    lateKey a x ∈ pickedSet D w z ↔ x ∈ suffixMiss w z := by
  rw [pickedSet,mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨y,_,eq⟩ := mem_image.mp h
      exact False.elim (late_ne_top x y eq.symm)
    · obtain ⟨y,hy,eq⟩ := mem_image.mp h
      rwa [lateKey_injective eq] at hy
  · exact fun h => .inr (mem_image_of_mem _ h)

theorem top_kept_iff {J : Deleted a} (hz : z ∈ cell D w J) (x : Fin (topDim a + 1)) :
    topKey a x ∉ J ↔ z.1 ∈ D.narrow ∧ dist (z.1 x) (D.centre z.1) < D.b := by
  classical
  rw [← show pickedSet D w z = J from hz, topKey_iff]
  simp [topMiss]

theorem suffix_kept_iff {J : Deleted a} (hz : z ∈ cell D w J)
    (i : Fin a.tail.length) (v : Fin (a.tail.get i)) :
    (⟨i.succ,v⟩ : NameAt a) ∉ J ↔ dist (z.2 (suffixIndex a i v)) 0 < w (suffixIndex a i v) := by
  rw [← show pickedSet D w z = J from hz, ← lateKey_index i v, lateKey_iff]
  simp [suffixMiss]

theorem suffixCount (i : Fin a.tail.length) :
    removed (a:=a) (pickedSet D w z) i.succ =
      (univ.filter (fun v : Fin (a.tail.get i) =>
        ¬dist (z.2 (suffixIndex a i v)) 0 < w (suffixIndex a i v))).card := by
  rw [← card_deleted,Fintype.card_subtype]
  congr 1
  apply filter_congr
  intro v _
  rw [← lateKey_index i v, lateKey_iff]
  simp [suffixMiss]


/-- The natural first-block indexing, transported to its full row size. -/
def splitTop (J : Deleted a) (hp : p + removed (a:=a) J (first a) = top a) :
    Fin (topDim a + 1) ≃ Fin p ⊕ Fin (removed (a:=a) J (first a)) :=
  (finCongr (dim_top a)).trans (splitLabels (a:=a) J (first a) hp)

theorem splitTop_kept {J : Deleted a} (hz : z ∈ cell D w J)
    (hp : p + removed (a:=a) J (first a) = top a) (u : Fin p) :
    z.1 ∈ D.narrow ∧ dist (z.1 ((splitTop (a:=a) J hp).symm (.inl u))) (D.centre z.1) < D.b := by
  apply (top_kept_iff D w z hz _).mp
  exact splitLabels_kept (a:=a) J (first a) hp u

/-- The compact reference uses the retained trace slice only in the
narrow case. Otherwise the whole first block has been removed. -/
theorem retained_top_cases {J : Deleted a} (hz : z ∈ cell D w J)
    (hp : p + removed (a:=a) J (first a) = top a) :
    (z.1 ∈ D.narrow ∧ 9*top a ≤ 10*p ∧ removed (a:=a) J (first a) < p) ∨
    (z.1 ∉ D.narrow ∧ p = 0) := by
  have eq := topCount D w z
  rw [show pickedSet D w z = J from hz] at eq
  have n : topDim a + 1 = top a := dim_top a
  have h := D.hi
  rcases top_dichotomy D z with ⟨hn,c⟩|⟨hn,c⟩
  · left; exact ⟨hn,by omega,by omega⟩
  · rw [c,card_univ,Fintype.card_fin] at eq
    exact .inr ⟨hn,by omega⟩

def splitLater (J : Deleted a) (i : Fin a.tail.length)
    (hp : p + removed (a:=a) J i.succ = laterDim a i) :
    Fin (laterDim a i) ≃ Fin p ⊕ Fin (removed (a:=a) J i.succ) :=
  (finCongr (suffix_size a i)).trans
    (splitLabels (a:=a) J i.succ (hp.trans (suffix_size a i)))

theorem splitLater_kept {J : Deleted a} (hz : z ∈ cell D w J) (i : Fin a.tail.length)
    (hp : p + removed (a:=a) J i.succ = laterDim a i) (u : Fin p) :
    dist (z.2 ((byBlock a).symm ⟨i,(splitLater (a:=a) J i hp).symm (.inl u)⟩)) 0 <
      w ((byBlock a).symm ⟨i,(splitLater (a:=a) J i hp).symm (.inl u)⟩) :=
  (suffix_kept_iff D w z hz i _).mp
    (splitLabels_kept (a:=a) J i.succ (hp.trans (suffix_size a i)) u)

#print axioms allLabels
#print axioms suffixCount
#print axioms splitLabels_iff
#print axioms splitLabels_gone
#print axioms splitTop_kept
#print axioms retained_top_cases
#print axioms splitLater_kept


end OPAC038.Torus.Iterated.Fitted.Outside
