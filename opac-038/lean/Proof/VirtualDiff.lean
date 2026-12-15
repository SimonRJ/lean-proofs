import VirtualBase
import FrobeniusPoly

/-! # Passing from unsigned counts to alternating coefficients -/
noncomputable section
open Equiv
namespace OPAC038.Virtual
open FrobeniusPoly
variable {n r : ℕ} {F G : Perm (Fin n) → ℤ}

def disjointAction (M A B : Type) [Group M] [MulAction M A] [MulAction M B] :
    MulAction M (A ⊕ B) where
  smul m := Sum.map (fun a => m • a) (fun b => m • b)
  one_smul := by
    intro x
    cases x with
    | inl a => exact congrArg Sum.inl (one_smul M a)
    | inr b => exact congrArg Sum.inr (one_smul M b)
  mul_smul := by
    intro g h x
    cases x with
    | inl a => exact congrArg Sum.inl (mul_smul g h a)
    | inr b => exact congrArg Sum.inr (mul_smul g h b)

theorem PermSum.add (a : PermSum F) (b : PermSum G) : PermSum (fun g => F g + G g) := by
  obtain ⟨A,hA,mA,ha⟩ := a
  obtain ⟨B,hB,mB,hb⟩ := b
  letI := disjointAction (Perm (Fin n)) A B
  refine ⟨A ⊕ B,inferInstance,inferInstance,?_⟩
  intro g
  have e : {a : A // g • a = a} ⊕ {b : B // g • b = b} ≃ {x : A ⊕ B // g • x = x} := by
    let f : {a : A // g • a = a} ⊕ {b : B // g • b = b} → {x : A ⊕ B // g • x = x}
      | .inl a => ⟨.inl a.val,congrArg Sum.inl a.property⟩
      | .inr b => ⟨.inr b.val,congrArg Sum.inr b.property⟩
    apply Equiv.ofBijective f
    constructor
    · rintro (a|a) (b|b) e
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (congrArg Subtype.val e)))
      · exact False.elim (Sum.inl_ne_inr (congrArg Subtype.val e))
      · exact False.elim (Sum.inr_ne_inl (congrArg Subtype.val e))
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (congrArg Subtype.val e)))
    · rintro ⟨a|b,h⟩
      · exact ⟨.inl ⟨a,Sum.inl.inj h⟩,rfl⟩
      · exact ⟨.inr ⟨b,Sum.inr.inj h⟩,rfl⟩
  dsimp only
  rw [ha,hb,fixedCount,fixedCount,fixedCount,← Nat.card_congr e,Nat.card_sum,Nat.cast_add]

theorem PermSum.signed (a : PermSum F) : Signed F :=
  ⟨_,_,a.add a,a,fun _ => by simp⟩

theorem Signed.sub (a : Signed F) (b : Signed G) : Signed (fun g => F g - G g) := by
  obtain ⟨u,v,hu,hv,p⟩ := a
  obtain ⟨s,t,hs,ht,q⟩ := b
  refine ⟨_,_,hu.add ht,hv.add hs,fun g => ?_⟩
  dsimp only
  rw [p,q]
  omega

theorem alt_signed (P : Perm (Fin n) → Poly r)
    (base : ∀ e : E r, PermSum (fun g => P g e)) (xs : List Reflection.Pair) (e : E r) :
    Signed (fun g => ((xs.map (fun p => X r p.1 - X r p.2)).prod * P g) e) := by
  induction xs generalizing e with
  | nil => simpa using (base e).signed
  | cons p xs ih =>
    let G := fun g => (xs.map (fun p => X r p.1 - X r p.2)).prod * P g
    have eq (g : Perm (Fin n)) :
        (((p::xs).map (fun p => X r p.1 - X r p.2)).prod * P g) e =
        G g (e - basis r p.1) - G g (e - basis r p.2) := by
      rw [List.map_cons,List.prod_cons,mul_assoc,mul_comm (X r p.1-X r p.2),mul_sub,
        sub_coeff,X,X,mono_coeff,mono_coeff]
    simp_rw [eq]
    exact (ih _).sub (ih _)

#print axioms alt_signed
end OPAC038.Virtual
