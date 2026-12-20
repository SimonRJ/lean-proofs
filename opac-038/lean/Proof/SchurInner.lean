import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
open LinearMap Module Representation
namespace OPAC038.Schur
variable {G : Type} [Group G]

/-- A finite-dimensional complex representation of a finite group. -/
structure Space (G : Type) [Group G] where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [fd : Module.Finite ℂ V]
  ρ : Representation ℂ G V

attribute [instance] Space.add Space.mod Space.fd

namespace Space
variable (U W : Space G)

def χ (g : G) := LinearMap.trace ℂ U.V (U.ρ g)

theorem χ_one : U.χ 1 = (finrank ℂ U.V : ℂ) := by
  rw [χ,map_one,trace_one]

def morph : Submodule ℂ (U.V →ₗ[ℂ] W.V) where
  carrier := {f | ∀ g x, f (U.ρ g x) = W.ρ g (f x)}
  zero_mem' := by intro g x; simp
  add_mem' := by intro f h hf hh g x; simp [hf g x, hh g x]
  smul_mem' := by intro r f hf g x; simp [hf g x]

def mult := finrank ℂ (morph U W)

theorem mult_pos (hu : Nontrivial U.V) : 0 < mult U U := by
  have e : LinearMap.id (R:=ℂ) (M:=U.V) ∈ morph U U := fun _ _ => rfl
  let i : morph U U := ⟨LinearMap.id,e⟩
  have he : i ≠ 0 := by
    intro h
    obtain ⟨x,hx⟩ := exists_ne (0:U.V)
    exact hx (congrArg (fun v : morph U U => v.val x) h)
  letI : Nontrivial (morph U U) := ⟨i,0,he⟩
  exact Module.finrank_pos

theorem trHom (g : G) :
    LinearMap.trace ℂ _ (Representation.linHom U.ρ W.ρ g) = U.χ g⁻¹ * W.χ g := by
  let e := dualTensorHomEquiv ℂ U.V W.V
  have h : e.conj (TensorProduct.map (U.ρ.dual g) (W.ρ g)) =
      Representation.linHom U.ρ W.ρ g := by
    rw [LinearEquiv.conj_apply]
    have a : e.toLinearMap ∘ₗ TensorProduct.map (U.ρ.dual g) (W.ρ g) =
         Representation.linHom U.ρ W.ρ g ∘ₗ e.toLinearMap :=
      dualTensorHom_comm U.ρ W.ρ g
    rw [a, LinearMap.comp_assoc, LinearEquiv.comp_coe,LinearEquiv.symm_trans_self,LinearEquiv.refl_toLinearMap, LinearMap.comp_id]
  rw [← h,trace_conj',trace_tensorProduct']
  change LinearMap.trace ℂ _ (Module.Dual.transpose (U.ρ g⁻¹)) * _ = _
  rw [trace_transpose']
  rfl

variable [Fintype G]

def avg := (Fintype.card G : ℂ)⁻¹ • ∑ g : G, Representation.linHom U.ρ W.ρ g

theorem avg_proj : LinearMap.IsProj (morph U W) (avg U W) := by
  constructor
  · intro f g x
    have z : Representation.linHom U.ρ W.ρ g (avg U W f) = avg U W f := by
      have h : (Representation.linHom U.ρ W.ρ g) *
          (∑ h, Representation.linHom U.ρ W.ρ h) = ∑ h, Representation.linHom U.ρ W.ρ h := by
        rw [Finset.mul_sum]
        simp_rw [← map_mul]
        exact Function.Bijective.sum_comp (Group.mulLeft_bijective g) _
      unfold avg
      rw [LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, h]
    have y := congrArg (fun k : U.V →ₗ[ℂ] W.V => k (U.ρ g x)) z
    change (Representation.linHom U.ρ W.ρ g (avg U W f)) (U.ρ g x) = _ at y
    rw [Representation.linHom_apply, comp_apply,comp_apply, ← Module.End.mul_apply,
      ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at y
    exact y.symm
  · intro f hf
    have he (g : G) : Representation.linHom U.ρ W.ρ g f = f := by
      ext x
      rw [Representation.linHom_apply,comp_apply,comp_apply,hf g⁻¹ x,
        ← Module.End.mul_apply, ← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
    unfold avg
    have ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, he, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ _ f,smul_smul,inv_mul_cancel₀ ne,one_smul]

theorem sum_inner : (∑ g : G, U.χ g⁻¹ * W.χ g) =
    (Fintype.card G : ℂ) * mult U W := by
  have h : LinearMap.trace ℂ _ (avg U W) = (mult U W : ℂ) := (avg_proj U W).trace
  have ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avg,map_smul,map_sum,smul_eq_mul] at h
  simp_rw [trHom] at h
  rw [← h, ← mul_assoc, mul_inv_cancel₀ ne,one_mul]

#print axioms sum_inner
end Space
end OPAC038.Schur
