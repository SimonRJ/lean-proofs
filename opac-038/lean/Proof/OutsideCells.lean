import FittedEstimates
import OutsidePivot

/-!
# A measurable partition of the actual exterior
The equality case on any face of the open core is assigned to the
deleted side. No boundary-null assumption is needed for this partition.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Clipped Spin
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample}
abbrev NameAt (a : Sample) := Labels.Label a.fittedPlan.ks

def topKey (a : Sample) (i : Fin (topDim a+1)) : NameAt a :=
  ⟨first a, Fin.cast (dim_top a) i⟩

def lateKey (a : Sample) (b : Fin (tail a)) : NameAt a :=
  ⟨(byBlock a b).1.succ, Fin.cast (suffix_size a _) (byBlock a b).2⟩

variable (D : Angles a) (w : Fin (tail a) → ℝ)
def topMiss (z : Space a) : Finset (Fin (topDim a+1)) := by
  classical
  exact univ.filter (fun i => ¬(z.1 ∈ D.narrow ∧ dist (z.1 i) (D.centre z.1) < D.b))

def suffixMiss (z : Space a) : Finset (Fin (tail a)) :=
  univ.filter (fun i => ¬dist (z.2 i) 0 < w i)

def pickedSet (z : Space a) : Deleted a :=
  (topMiss D z).image (topKey a) ∪ (suffixMiss w z).image (lateKey a)

def cell (J : Deleted a) : Set (Space a) := {z | pickedSet D w z = J}

theorem empty_iff (z : Space a) : pickedSet D w z = ∅ ↔ z ∈ D.core w := by
  classical
  simp only [pickedSet,union_eq_empty, image_eq_empty,topMiss,suffixMiss,
    filter_eq_empty_iff,mem_univ,forall_const,not_not]
  exact ⟨fun h => ⟨(@h.1 ⟨0,D.hi⟩).1,fun i => (@h.1 i).2,@h.2⟩,
    fun h => ⟨fun {i} => ⟨h.1,h.2.1 i⟩,fun {i} => h.2.2 i⟩⟩

theorem cell_cover (z : Space a) :
    z ∈ (D.core w)ᶜ ↔ ∃! J : Deleted a, J ∈ Labels.choices (NameAt a) ∧ z ∈ cell D w J := by
  change ¬z ∈ D.core w ↔ _
  rw [← empty_iff]
  constructor
  · intro h
    exact ⟨pickedSet D w z,⟨by simp [Labels.choices,h],rfl⟩,fun _ u => Eq.symm u.2⟩
  · rintro ⟨J,⟨m,h⟩,_⟩
    exact (show pickedSet D w z = J from h).symm ▸ (mem_erase.mp m).1

theorem cell_measurable (J : Deleted a) : MeasurableSet (cell D w J) := by
  classical
  have t (i) : MeasurableSet {z : Space a | i ∈ topMiss D z} := by
    simp only [topMiss,mem_filter,mem_univ,true_and]
    exact (MeasurableSet.inter (measurable_fst D.narrow_open.measurableSet)
      (measurableSet_lt (((measurable_pi_apply i).comp measurable_fst).dist
      (D.centre_measurable.comp measurable_fst)) measurable_const)).compl
  have l (b) : MeasurableSet {z : Space a | b ∈ suffixMiss w z} := by
    simp only [suffixMiss,mem_filter,mem_univ,true_and]
    exact (measurableSet_lt (((measurable_pi_apply b).comp measurable_snd).dist
      measurable_const) measurable_const).compl
  have test (k : NameAt a) : MeasurableSet {z | k ∈ pickedSet D w z} := by
    simp only [pickedSet,mem_union,mem_image,Set.setOf_or,Set.setOf_exists,Set.setOf_and]
    exact (MeasurableSet.iUnion fun i => (t i).inter (MeasurableSet.const _)).union
      (MeasurableSet.iUnion fun i => (l i).inter (MeasurableSet.const _))
  simp only [cell,Finset.ext_iff,Set.setOf_forall]
  apply MeasurableSet.iInter
  intro k
  by_cases h : k ∈ J
  · simpa only [h,iff_true] using test k
  · simpa only [h,iff_false] using (test k).compl

theorem topCount (z : Space a) :
    removed (a:=a) (pickedSet D w z) (first a) = (topMiss D z).card := by
  classical
  have eq : ((pickedSet D w z).filter fun j => j.1 = first a) =
      (topMiss D z).image (topKey a) := by
    ext k
    constructor
    · intro h
      obtain ⟨m,p⟩ := mem_filter.mp h
      rcases mem_union.mp m with h|h
      · exact h
      obtain ⟨b,_,rfl⟩ := mem_image.mp h
      exact False.elim (Fin.succ_ne_zero _ p)
    · intro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_union.mpr (.inl (mem_image_of_mem _ hb)),rfl⟩
  rw [removed,eq,card_image_of_injective]
  intro i j h
  have t : Fin.cast (dim_top a) i = Fin.cast (dim_top a) j := by
    exact eq_of_heq (Sigma.mk.inj h).2
  exact (Fin.cast_injective _ t)

theorem top_dichotomy (z : Space a) :
    (z.1 ∈ D.narrow ∧ 10 * (topMiss D z).card ≤ topDim a + 1) ∨
    (z.1 ∉ D.narrow ∧ topMiss D z = univ) := by
  classical
  by_cases hn : z.1 ∈ D.narrow
  · left
    refine ⟨hn,?_⟩
    obtain ⟨X,y,e,j,_,c,I,u,b⟩ := pivot_spec D.small (D.narrow_active hn)
    have sub : I ⊆ (topMiss D z)ᶜ := by
      intro i hi
      simp only [mem_compl,topMiss,mem_filter,mem_univ,true_and,not_not]
      refine ⟨hn,?_⟩
      rw [D.centre_narrow hn,← j,← e]
      change dist (X i:UnitAddCircle) (y:UnitAddCircle) < D.b
      have t := close_iff.mp (u.near i hi)
      have s : dist (y:UnitAddCircle) (c:UnitAddCircle) ≤ D.b/3 :=
        close_iff.mp ⟨0,by simpa using b⟩
      rw [dist_comm (y:UnitAddCircle)] at s
      exact (dist_triangle _ (c:UnitAddCircle) _).trans_lt (by linarith [D.small.pos])
    have sz := card_le_card sub
    rw [card_compl,Fintype.card_fin] at sz
    have hs := u.size
    omega
  · right
    exact ⟨hn,by simp [topMiss,hn]⟩

#print axioms empty_iff
#print axioms cell_cover
#print axioms cell_measurable
#print axioms topCount
#print axioms top_dichotomy
end OPAC038.Torus.Iterated.Fitted.Outside
