import SchurSplit
import SchurNorm
import SchurPerm

/-!
# Irreducibility from the square norm of a virtual permutation character

Choose a difference with minimal negative dimension. A nonzero
intertwiner would allow cancellation. The norm identity therefore
leaves only one nonzero summand. The sign at the identity determines
which one. A proper invariant subspace would contribute at least two
to the squared norm after splitting off an invariant complement.
-/
noncomputable section
open Module Equiv
namespace OPAC038.Schur
namespace Space
variable {G : Type} [Group G] [Fintype G]

theorem simple_of_norm (U : Space G)
    (hu : (∑ g : G, U.χ g⁻¹ * U.χ g) = (Fintype.card G : ℂ)) :
    Nontrivial U.V ∧ ∀ p, U.stable p → p = ⊥ ∨ p = ⊤ := by
  constructor
  · by_contra h
    have ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [U.zero_char h,Ne.symm ne] at hu
  · intro p hp
    by_cases h : p = ⊥
    · exact .inl h
    right
    obtain ⟨q,hq,c⟩ := U.compl hp
    by_contra ht
    have hn : q ≠ ⊥ := by
      intro he
      exact ht (by simpa only [he,sup_bot_eq] using c.sup_eq_top)
    have a := (U.part p hp).mult_pos (Submodule.nontrivial_iff_ne_bot.mpr h)
    have b := (U.part q hq).mult_pos (Submodule.nontrivial_iff_ne_bot.mpr hn)
    simp_rw [U.split hp hq c] at hu
    have t := (U.part p hp).norm_add (U.part q hq) hu
    omega

/-- The negative term has minimal dimension among all realisations. -/
theorem minimal (F : G → ℤ)
    (h : ∃ U W : Space G, ∀ g, U.χ g - W.χ g = (F g : ℂ)) :
    ∃ U W : Space G, U.mult W = 0 ∧ ∀ g, U.χ g - W.χ g = (F g : ℂ) := by
  classical
  let P := fun d : ℕ => ∃ U W : Space G, finrank ℂ W.V = d ∧
    ∀ g, U.χ g - W.χ g = (F g : ℂ)
  have h₀ : ∃ d, P d := by
    obtain ⟨U,W,eq⟩ := h
    exact ⟨_,U,W,rfl,eq⟩
  obtain ⟨U,W,dim,eq⟩ := Nat.find_spec h₀
  refine ⟨U,W,?_,eq⟩
  by_contra ne
  obtain ⟨f,hf,nf⟩ := U.exists_hom W (Nat.pos_of_ne_zero ne)
  obtain ⟨A,B,lt,id⟩ := U.cancel_hom W f hf nf
  have alt : P (finrank ℂ B.V) := ⟨A,B,rfl,fun g => (id g).symm.trans (eq g)⟩
  exact (not_le_of_gt (lt.trans_eq dim)) (Nat.find_min' h₀ alt)

theorem realise (F : G → ℤ)
    (h : ∃ U W : Space G, ∀ g, U.χ g - W.χ g = (F g : ℂ))
    (sym : ∀ g, F g⁻¹ = F g) (unit : (∑ g, F g ^ 2) = (Fintype.card G : ℤ))
    (nonneg : 0 ≤ F 1) :
    ∃ U : Space G, Nontrivial U.V ∧ (∀ p, U.stable p → p = ⊥ ∨ p = ⊤) ∧
      ∀ g, U.χ g = (F g : ℂ) := by
  obtain ⟨U,W,m,eq⟩ := minimal F h
  have h₀ : (∑ g : G, (U.χ g⁻¹ - W.χ g⁻¹) * (U.χ g - W.χ g)) =
      (Fintype.card G : ℂ) := by
    simp_rw [eq,sym,← sq]
    exact_mod_cast unit
  have hz : ¬ Nontrivial W.V := by
    intro hw
    have hw' : 0 < finrank ℂ W.V := Module.finrank_pos
    have id : (finrank ℂ U.V : ℤ) - (finrank ℂ W.V : ℤ) = F 1 := by
      have c := eq 1
      rw [χ_one,χ_one] at c
      exact_mod_cast c
    have hd : 0 < finrank ℂ U.V := by omega
    have ha := U.mult_pos (Module.finrank_pos_iff.mp hd)
    have hb := W.mult_pos hw
    have d := U.norm_sub W h₀
    rw [m] at d
    omega
  simp_rw [W.zero_char hz,sub_zero] at h₀ eq
  obtain ⟨hu,p⟩ := U.simple_of_norm h₀
  exact ⟨U,hu,p,eq⟩

end Space

/-- An actual irreducible complex representation. Irreducibility is
    stated directly using invariant complex linear subspaces. -/
theorem irreducible {n : ℕ} (F : Perm (Fin n) → ℤ)
    (virt : Virtual.Signed F)
    (unit : (∑ g, F g ^ 2) = (Fintype.card (Perm (Fin n)) : ℤ))
    (nonneg : 0 ≤ F 1) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ (Perm (Fin n)) V),
      Nontrivial V ∧ (∀ U : Submodule ℂ V, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) ∧
      ∀ g, LinearMap.trace ℂ V (ρ g) = (F g : ℂ) := by
  obtain ⟨sym,h⟩ := signed_realise virt
  obtain ⟨U,nt,p,r⟩ := Space.realise F h sym unit nonneg
  exact ⟨U.V,U.add,U.mod,U.fd,U.ρ,nt,p,r⟩

#print axioms Space.simple_of_norm
#print axioms Space.minimal
#print axioms Space.realise
#print axioms irreducible
#check irreducible
end OPAC038.Schur
