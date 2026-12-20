import QuantRateFormulaRow
import ShiftDisc

/-! The forward and reverse roots are exactly the ordered pairs of
distinct labels in nondecreasing block order. This gives an identity
for the complex product, including every reversed within-block factor. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside.Formula
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

abbrev Ord (a : Sample) := Fin (WindowLaw.rank a.row)
def rootOf (e : Ord a × Ord a) : Pair := (e.1.val,e.2.val)

def edges (a : Sample) : Finset (Ord a × Ord a) := (univ ×ˢ univ).filter fun e =>
  e.1 ≠ e.2 ∧ (physicalLabel a e.1).1 ≤ (physicalLabel a e.2).1

theorem mem_edges (k l : Ord a) :
    (k,l) ∈ edges a ↔ (k.val,l.val) ∈ reverseAll 0 a.ks ++ roots (WindowLaw.rank a.row) := by
  simp only [edges,mem_filter,mem_product,mem_univ,true_and,List.mem_append,Phase.all_spec,
    zero_add,Nat.sub_zero,roots_spec,a.len]
  have e₁ := slot a k
  have e₂ := slot a l
  constructor
  · rintro ⟨ne,lt⟩
    rcases lt_or_gt_of_ne ne with h|h
    · exact .inr ⟨h,l.isLt⟩
    have t := Phase.slot_mono a.ks l k h.le
    exact .inl ⟨Nat.zero_le _,h,k.isLt,by omega⟩
  · rintro (⟨_,lt,_,eq⟩|⟨lt,_⟩)
    · exact ⟨ne_of_gt lt,by omega⟩
    · have t := Phase.slot_mono a.ks k l lt.le
      exact ⟨ne_of_lt lt,by omega⟩

theorem all_edges (a : Sample) :
    (reverseAll 0 a.ks ++ roots (WindowLaw.rank a.row)).toFinset =
    (edges a).image (rootOf (a:=a)) := by
  ext ⟨k,l⟩
  rw [List.mem_toFinset,mem_image]
  constructor
  · intro h
    have hi : k < WindowLaw.rank a.row ∧ l < WindowLaw.rank a.row := by
      rcases List.mem_append.mp h with t|t
      · exact backward a.len _ t
      · exact forward _ _ t
    exact ⟨(⟨k,hi.1⟩,⟨l,hi.2⟩),(mem_edges _ _).mpr h,rfl⟩
  · rintro ⟨⟨u,v⟩,h,e⟩
    rw [← e]
    exact (mem_edges _ _).mp h

def edgeFactor (V : NodeList a) (u v : NameAt a) : ℂ :=
  if u ≠ v ∧ u.1 ≤ v.1 then 1 - V v.1 v.2 / V u.1 u.2 else 1

theorem disc_eq (ρ : Radii) (x : T (WindowLaw.rank a.row)) (V : NodeList a)
    (h : Matches ρ x V) :
    discriminant ρ (reverseAll 0 a.ks) x * discriminant ρ (roots (WindowLaw.rank a.row)) x =
      ∏ i, ∏ j, ∏ u, ∏ v, edgeFactor V ⟨i,u⟩ ⟨j,v⟩ := by
  have inj : Function.Injective (rootOf (a:=a)) := by
    rintro ⟨k,l⟩ ⟨m,n⟩ e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact Prod.ext (Fin.ext e₁) (Fin.ext e₂)
  have lab : Function.Injective (physicalLabel a) := (physicalEquiv a).injective
  have nd : (reverseAll 0 a.ks ++ roots (WindowLaw.rank a.row)).Nodup :=
    Disc.nd (N a) _ a.tail
  rw [discriminant,discriminant,← List.prod_append,← List.map_append,
    ← List.prod_toFinset _ nd,all_edges,prod_image inj.injOn,edges,prod_filter,prod_product]
  have e (k l : Ord a) :
      (if k ≠ l ∧ (physicalLabel a k).1 ≤ (physicalLabel a l).1 then
        weyl ρ (rootOf (a:=a) (k,l)) x else 1) =
        edgeFactor V (physicalLabel a k) (physicalLabel a l) := by
    have q : wave ρ k (-1) x = (V (physicalLabel a k).1 (physicalLabel a k).2)⁻¹ := by
      simpa only [Nat.cast_one,pow_one,h k] using wave_negative ρ x k 1
    simp only [edgeFactor,show physicalLabel a k ≠ physicalLabel a l ↔ k ≠ l from not_congr lab.eq_iff]
    have y : wave ρ l 1 x = V (physicalLabel a l).1 (physicalLabel a l).2 := h l
    simp only [rootOf,weyl,q,y,div_eq_inv_mul]
  change (∏ k, ∏ l, if k ≠ l ∧ (physicalLabel a k).1 ≤ (physicalLabel a l).1
      then weyl ρ (rootOf (a:=a) (k,l)) x else 1) = _
  simp_rw [e,prod_names a (edgeFactor V _)]
  rw [prod_names a (fun q => ∏ j, ∏ v, edgeFactor V q ⟨j,v⟩)]
  exact prod_congr rfl fun _ _ => prod_comm

theorem disc_split (V : NodeList a) :
    (∏ i, ∏ j, ∏ u, ∏ v, edgeFactor V ⟨i,u⟩ ⟨j,v⟩) =
      (∏ i, ∏ j, ∏ u, ∏ v, if i < j then 1 - V j v / V i u else 1) *
      (∏ i, ∏ u, ∏ v, if u = v then (1:ℂ) else 1 - V i u / V i v) := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (fun j =>
    ∏ u, ∏ v, if i < j then 1 - V j v / V i u else 1) (mem_univ i)]
  simp only [lt_self_iff_false,if_false,prod_const_one,mul_one]
  congr 1
  · refine prod_congr rfl fun j hj => prod_congr rfl fun u _ => prod_congr rfl fun v _ => ?_
    have ne := (mem_erase.mp hj).1
    have h : (⟨i,u⟩ : NameAt a) ≠ ⟨j,v⟩ := fun e => ne (congrArg Sigma.fst e).symm
    simp only [edgeFactor,h,ne_eq,not_false_eq_true,true_and,le_iff_lt_or_eq,ne.symm,or_false]
  · rw [prod_comm]
    refine prod_congr rfl fun u _ => prod_congr rfl fun v _ => ?_
    by_cases h : u = v
    · simp [edgeFactor,h]
    · have e : (⟨i,v⟩ : NameAt a) ≠ ⟨i,u⟩ := by simpa using (Ne.symm h)
      simp [edgeFactor,h,e]

#print axioms disc_eq
#print axioms disc_split
end OPAC038.Torus.Iterated.Fitted.Outside.Formula
