import SchurCount

/-! The sign character as a one-dimensional irreducible complex representation. -/
noncomputable section
namespace OPAC038.Schur
open Equiv SignCharacter
variable {n : ℕ}

def signRep (n : ℕ) : Representation ℂ (Perm (Fin n)) ℂ where
  toFun g := ((Perm.sign g : ℤ) : ℂ) • (1 : Module.End ℂ ℂ)
  map_one' := by simp
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro x
    simp [Module.End.mul_apply,Units.val_mul,mul_assoc,mul_left_comm]

theorem sign_trace (g : Perm (Fin n)) :
    LinearMap.trace ℂ ℂ (signRep n g) = ((Perm.sign g : ℤ) : ℂ) := by
  change LinearMap.trace ℂ ℂ (((Perm.sign g : ℤ) : ℂ) • (1 : Module.End ℂ ℂ)) = _
  rw [map_smul,LinearMap.trace_one,Module.finrank_self,Nat.cast_one,smul_eq_mul,mul_one]

theorem sign_irreducible (n : ℕ) :
    Nontrivial ℂ ∧
      ∀ U : Submodule ℂ ℂ, (∀ g x, x ∈ U → signRep n g x ∈ U) → U = ⊥ ∨ U = ⊤ := by
  refine ⟨inferInstance,fun U _ => ?_⟩
  by_cases h : U = ⊥
  · exact .inl h
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  right
  apply top_unique
  intro y _
  have r := U.smul_mem (y/x) hx
  rwa [smul_eq_mul,div_mul_cancel₀ _ h0] at r

theorem sign_trace_count (n : ℕ) :
    Nat.card {C : Classes n //
        (LinearMap.trace ℂ ℂ (signRep n (representative C))).re < 0} =
      Reduction.signCount n := by
  have h : (fun C : Classes n =>
        (LinearMap.trace ℂ ℂ (signRep n (representative C))).re < 0) =
      fun C => (Perm.sign (representative C) : ℤ) < 0 := by
    funext C
    rw [sign_trace,Complex.intCast_re]
    exact propext (by exact_mod_cast Iff.rfl)
  rw [h,signCount_eq]

/-- Transfer the subspace criterion to Mathlib's simple-module predicate. -/
theorem simple_of_subspaces {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (nt : Nontrivial V)
    (si : ∀ U : Submodule ℂ V, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule := by
  apply ρ.mapSubmodule.isSimpleOrder_iff.mp
  refine { toNontrivial := inferInstance, eq_bot_or_eq_top := ?_ }
  intro p
  exact (si p.val (fun g _ hx => ρ.mem_invtSubmodule.mp p.property g hx)).imp
    (fun h => Subtype.ext h) (fun h => Subtype.ext h)

theorem sign_simple (n : ℕ) :
    IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) (signRep n).asModule :=
  simple_of_subspaces _ (sign_irreducible n).1 (sign_irreducible n).2

theorem wins_traces (h : Winning n) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      Nat.card {C : Classes n //
        (LinearMap.trace ℂ ℂ (signRep n (representative C))).re < 0} <
      Nat.card {C : Classes n //
        (LinearMap.trace ℂ V (ρ (representative C))).re < 0} := by
  obtain ⟨V,add,mod,fd,ρ,nt,si,real,lt⟩ := h
  refine ⟨V,add,mod,fd,ρ,simple_of_subspaces ρ nt si,real,?_⟩
  rw [sign_trace_count,← signCount_eq]
  exact lt

#print axioms sign_trace
#print axioms sign_simple
#print axioms sign_irreducible
#print axioms sign_trace_count
#print axioms wins_traces
end OPAC038.Schur
