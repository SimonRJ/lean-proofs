import ShiftTrace
import ShiftWeyl

/-!
# Cancelling the top Weyl factors on the smooth pivot chart

The selected directed factors are a subset of the actual roots and
reverse roots. The residual bound uses a continuous majorant, including
at collisions. It does not assert a small bound relative to core mass.
-/

noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Torus Reflection EqualBlock Outlier Clipped

variable {N m M : ℕ}

namespace Disc

def allPairs (N m : ℕ) (t : List ℕ) :=
  (reverseAll 0 (N::t) ++ roots m).toFinset

def swapVal (ij : Fin N × Fin N) : Pair := (ij.2.val,ij.1.val)

def selected (I : Finset (Fin N)) :=
  (((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
    (fun ij => ij.1 ≠ ij.2 ∧ (ij.1 ∉ I ∨ ij.2 ∉ I))).image swapVal

theorem injective : Function.Injective (swapVal (N:=N)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  obtain ⟨a,b⟩ := Prod.mk.inj h
  exact Prod.ext (Fin.ext b) (Fin.ext a)

theorem subset (hn : N ≤ m) (t : List ℕ) (I : Finset (Fin N)) :
    selected I ⊆ allPairs N m t := by
  intro p hp
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hp
  have v : i ≠ j := (mem_filter.mp h).2.1
  simp only [allPairs,swapVal,List.mem_toFinset,List.mem_append,reverseAll,
    Phase.back_spec,roots_spec]
  omega

theorem nd (N m : ℕ) (t : List ℕ) : (reverseAll 0 (N::t) ++ roots m).Nodup := by
  rw [List.nodup_append]
  refine ⟨Phase.all_nd _ _,roots_nd _,?_⟩
  rintro ⟨i,j⟩ hi hj
  rw [Phase.all_spec] at hi
  rw [roots_spec] at hj
  omega

theorem full (M N : ℕ) (t : List ℕ) (U : T m) :
    let ρ := (Pivot.path M (N::t) m).radius U
    ‖discriminant ρ (reverseAll 0 (N::t)) U * discriminant ρ (roots m) U‖ =
      ∏ p ∈ allPairs N m t, ‖Phase.node M (N::t) U p‖ := by
  intro ρ
  change ‖((reverseAll 0 (N::t)).map (Phase.node M (N::t) U)).prod *
      ((roots m).map (Phase.node M (N::t) U)).prod‖ = _
  rw [← List.prod_append,← List.map_append,← List.prod_toFinset _ (nd N m t),norm_prod]
  rfl

theorem top_angle (hn : N ≤ m) (U : T m) (R : ℝ) (i : Fin N) :
    let V := U ∘ Fin.castLE hn
    Pivot.angle U (Fin.castLE hn i) =
      rotation (Clipped.pivot R V) * node (offsets R V) 0 0 i := by
  intro V
  rw [Pivot.angle,relative_angle (Clipped.pivot R V) (U (Fin.castLE hn i))]
  simp only [node,Pi.zero_apply,Complex.ofReal_zero,zero_add,add_zero,offsets]
  rfl

theorem top_pair (M : ℕ) (hn : N ≤ m) (t : List ℕ) (U : T m) (R : ℝ) (i j : Fin N) :
    let X := offsets R (U ∘ Fin.castLE hn)
    Phase.node M (N::t) U (swapVal (i,j)) = 1 - node X 0 0 i / node X 0 0 j := by
  intro X
  let V := U ∘ Fin.castLE hn
  have p : rotation (Clipped.pivot R V) ≠ 0 := by
    intro e
    have h := rotation_unit (Clipped.pivot R V)
    rw [e,norm_zero] at h
    exact zero_ne_one h
  have sl : Pivot.slot (N::t) (Fin.castLE hn j) = Pivot.slot (N::t) (Fin.castLE hn i) := by
    rw [Pivot.slot,if_pos (show (Fin.castLE hn j).val < N from j.isLt),
      Pivot.slot,if_pos (show (Fin.castLE hn i).val < N from i.isLt)]
  change Phase.node M (N::t) U ((Fin.castLE hn j).val,(Fin.castLE hn i).val) = _
  rw [Phase.inner M (N::t) U _ _ sl,top_angle hn U R i,top_angle hn U R j,
    mul_div_mul_left _ _ p]

theorem exact_product (M : ℕ) (hn : N ≤ m) (t : List ℕ) (U : T m) (R : ℝ)
    (I : Finset (Fin N)) :
    touched M (offsets R (U ∘ Fin.castLE hn)) 0 0 I =
      ∏ p ∈ selected I, (‖Phase.node M (N::t) U p‖ / radius M 1) := by
  rw [touched,selected,prod_image injective.injOn,prod_filter,prod_product]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  rw [top_pair M hn t U R i j]

/-- A product comparison that remains valid if some selected weights
    vanish. Only the fixed normalising scale τ is required to be positive. -/
theorem split_bound (A B : Finset Pair) (sub : B ⊆ A) (z : Pair → ℝ)
    (nz : ∀ i, 0 ≤ z i) {τ : ℝ} (p : 0 < τ) :
    (∏ i ∈ A, z i) ≤ (∏ i ∈ A, (z i+τ)) * ∏ i ∈ B, (z i/τ) := by
  rw [← prod_sdiff sub,← prod_sdiff sub,mul_assoc,← prod_mul_distrib]
  refine mul_le_mul (prod_le_prod (fun i _ => nz i)
    (fun i _ => le_add_of_nonneg_right p.le))
    (prod_le_prod (fun i _ => nz i) ?_) (prod_nonneg fun i _ => nz i)
    (prod_nonneg fun i _ => add_nonneg (nz i) p.le)
  intro i _
  rw [← mul_div_assoc,le_div_iff₀ p]
  linarith only [sq_nonneg (z i)]

def major (M N : ℕ) (t : List ℕ) (U : T m) :=
  ∏ i ∈ allPairs N m t, (‖Phase.node M (N::t) U i‖ + radius M 1)

theorem major_cont (M N m : ℕ) (t : List ℕ) :
    Continuous (major (m:=m) M N t) := by
  let P := Pivot.path M (N::t) m
  apply continuous_finset_prod
  intro i _
  have a : Continuous (fun U => weyl (P.radius U) i U) :=
    continuous_const.sub ((P.cont i.1 _).mul (P.cont i.2 _))
  exact a.norm.add continuous_const

end Disc

open Disc

/-- One constant works simultaneously for all pivot radii and all label
    choices. In particular a zero of the removed product is also a zero
    of the full discriminant, with no division by a Weyl factor. -/
theorem disc_touched (p : 0 < M) (hn : N ≤ m) (t : List ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : T m) (R : ℝ) (I : Finset (Fin N)),
      let ρ := (Pivot.path M (N::t) m).radius U
      ‖discriminant ρ (reverseAll 0 (N::t)) U * discriminant ρ (roots m) U‖ ≤
        C * touched M (offsets R (U ∘ Fin.castLE hn)) 0 0 I := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (major_cont M N m t).continuousOn
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro U R I ρ
  have b : major M N t U ≤ max 0 C :=
    (le_abs_self _).trans ((hC U (Set.mem_univ _)).trans (le_max_right _ _))
  apply le_trans _ (mul_le_mul_of_nonneg_right b (touched_nonneg _ _ _ _ _))
  rw [exact_product M hn t U R I]
  change ‖discriminant ((Pivot.path M (N::t) m).radius U) (reverseAll 0 (N::t)) U *
      discriminant ((Pivot.path M (N::t) m).radius U) (roots m) U‖ ≤ _
  rw [full M N t U]
  exact split_bound _ _ (Disc.subset hn t I) (fun i => ‖Phase.node M (N::t) U i‖)
    (fun _ => norm_nonneg _) (by unfold radius Tilt.Saddle.startBlock;positivity)

end OPAC038.Shift

