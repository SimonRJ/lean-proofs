import SchurInner
import Mathlib.Tactic.Abel
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Submodule

/-!
# Cancelling a common summand of virtual characters

Maschke's theorem supplies invariant complements. An equivariant map
identifies the complement of its kernel with its range.
-/
noncomputable section
open LinearMap Module Representation
namespace OPAC038.Schur.Space
variable {G : Type} [Group G] (U W : Space G)

def stable (p : Submodule ℂ U.V) := ∀ g x, x ∈ p → U.ρ g x ∈ p

def part (p : Submodule ℂ U.V) (h : U.stable p) : Space G where
  V := p
  ρ := {
    toFun := fun g => (U.ρ g).restrict (fun {x} hx => h g x hx)
    map_one' := by ext x; exact congrArg (fun f : Module.End ℂ U.V => f x) U.ρ.map_one
    map_mul' := by intro g t; ext x; exact congrArg (fun f : Module.End ℂ U.V => f x) (U.ρ.map_mul g t)
  }

theorem split {p q : Submodule ℂ U.V} (hp : U.stable p) (hq : U.stable q)
    (h : IsCompl p q) (g : G) :
    U.χ g = (U.part p hp).χ g + (U.part q hq).χ g := by
  let e := p.prodEquivOfIsCompl q h
  let f : Module.End ℂ p := (U.part p hp).ρ g
  let b : Module.End ℂ q := (U.part q hq).ρ g
  have a : e.conj (prodMap f b) = U.ρ g := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨v,w⟩,rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply,comp_apply,comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact (map_add (U.ρ g) v.val w.val).symm
  rw [χ,← a,trace_conj',trace_prodMap']
  rfl

variable [Fintype G]
theorem compl {p : Submodule ℂ U.V} (hp : U.stable p) :
    ∃ q, U.stable q ∧ IsCompl p q := by
  let P : U.ρ.invtSubmodule := ⟨p, U.ρ.mem_invtSubmodule.mpr (fun g _ h => hp g _ h)⟩
  let e := U.ρ.mapSubmodule
  obtain ⟨Q,h⟩ := MonoidAlgebra.Submodule.exists_isCompl (e P)
  have c : IsCompl P (e.symm Q) := e.isCompl_iff.mpr (by rw [e.apply_symm_apply]; exact h)
  refine ⟨(e.symm Q).val,?_,?_⟩
  · exact fun g x hx => U.ρ.mem_invtSubmodule.mp (e.symm Q).property g hx
  · rw [isCompl_iff,disjoint_iff,codisjoint_iff]
    exact ⟨congrArg Subtype.val c.inf_eq_bot,congrArg Subtype.val c.sup_eq_top⟩

theorem cancel_hom (f : U.V →ₗ[ℂ] W.V) (hf : f ∈ U.morph W) (ne : f ≠ 0) :
    ∃ A B : Space G, finrank ℂ B.V < finrank ℂ W.V ∧
      ∀ g, U.χ g - W.χ g = A.χ g - B.χ g := by
  have hk : U.stable (ker f) := by
    intro g x hx
    rw [mem_ker,hf g x,mem_ker.mp hx,map_zero]
  have hr : W.stable (range f) := by
    intro g y hy
    obtain ⟨x,rfl⟩ := hy
    exact ⟨_,hf g x⟩
  obtain ⟨p,hp,k⟩ := U.compl hk
  obtain ⟨q,hq,r⟩ := W.compl hr
  let e := (Submodule.quotientEquivOfIsCompl (ker f) p k).symm.trans f.quotKerEquivRange
  have eq (g : G) : (U.part p hp).χ g = (W.part (range f) hr).χ g := by
    have a : e.conj ((U.part p hp).ρ g) = (W.part (range f) hr).ρ g := by
      apply LinearMap.ext
      intro y
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [LinearEquiv.conj_apply,comp_apply,comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
      exact Subtype.ext (hf g x.val)
    rw [χ, χ, ← a]
    exact (trace_conj' ((U.part p hp).ρ g) e).symm
  refine ⟨U.part _ hk,W.part _ hq,?_,?_⟩
  · have t : q < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun h => ne ?_
      apply LinearMap.range_eq_bot.mp
      simpa only [h,inf_top_eq] using r.inf_eq_bot
    exact Submodule.finrank_lt_finrank_of_lt t |>.trans_eq (finrank_top ℂ W.V)
  · intro g
    rw [U.split hk hp k g,W.split hr hq r g,eq]
    abel

#print axioms cancel_hom
end OPAC038.Schur.Space
