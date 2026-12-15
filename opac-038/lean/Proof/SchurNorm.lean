import SchurInner
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Norm computations for a difference and sum of two characters. -/
noncomputable section
open Module
namespace OPAC038.Schur.Space
variable {G : Type} [Group G] [Fintype G] (U W : Space G)

theorem mult_symm : U.mult W = W.mult U := by
  have e : (∑ g : G, U.χ g⁻¹ * W.χ g) = ∑ g : G, W.χ g⁻¹ * U.χ g := by
    refine Fintype.sum_equiv (Equiv.inv G) _ _ ?_
    intro g
    simp [mul_comm]
  rw [sum_inner,sum_inner] at e
  have ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact Nat.cast_injective (R:=ℂ) (mul_left_cancel₀ ne e)

theorem norm_sub
    (hn : (∑ g : G, (U.χ g⁻¹ - W.χ g⁻¹) * (U.χ g - W.χ g)) = (Fintype.card G : ℂ)) :
    U.mult U + W.mult W = 1 + 2*U.mult W := by
  have h (g : G) : (U.χ g⁻¹ - W.χ g⁻¹) * (U.χ g - W.χ g) =
      U.χ g⁻¹ * U.χ g + W.χ g⁻¹ * W.χ g -
        (U.χ g⁻¹ * W.χ g + W.χ g⁻¹ * U.χ g) := by ring
  simp_rw [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_inner] at hn
  rw [W.mult_symm U] at hn
  have ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Nat.cast_injective (R:=ℂ)
  apply mul_left_cancel₀ ne
  push_cast
  linear_combination hn

theorem norm_add
    (hn : (∑ g : G, (U.χ g⁻¹ + W.χ g⁻¹) * (U.χ g + W.χ g)) = (Fintype.card G : ℂ)) :
    U.mult U + W.mult W + (U.mult W + W.mult U) = 1 := by
  have h (g : G) : (U.χ g⁻¹ + W.χ g⁻¹) * (U.χ g + W.χ g) =
      U.χ g⁻¹ * U.χ g + W.χ g⁻¹ * W.χ g +
        (U.χ g⁻¹ * W.χ g + W.χ g⁻¹ * U.χ g) := by ring
  simp_rw [h,Finset.sum_add_distrib,sum_inner] at hn
  have ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Nat.cast_injective (R:=ℂ)
  apply mul_left_cancel₀ ne
  push_cast
  linear_combination hn

theorem zero_char (h : ¬ Nontrivial U.V) (g : G) : U.χ g = 0 := by
  haveI := not_nontrivial_iff_subsingleton.mp h
  rw [χ,Subsingleton.elim (U.ρ g) 0,map_zero]

theorem exists_hom (p : 0 < U.mult W) :
    ∃ f, f ∈ U.morph W ∧ f ≠ 0 := by
  haveI := (Module.finrank_pos_iff (R:=ℂ) (M:=U.morph W)).mp p
  obtain ⟨f,hf⟩ := exists_ne (0:U.morph W)
  exact ⟨f.val,f.property,fun h => hf (Subtype.ext h)⟩

#print axioms norm_sub
#print axioms norm_add
end OPAC038.Schur.Space
