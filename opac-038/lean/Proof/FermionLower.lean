import FermionPair
import VirtualWords
noncomputable section
namespace OPAC038.Fermion
open FrobeniusPoly Finset
theorem lowering {r : ℕ} (P : Poly r) (k : ℕ) (x : E r) :
    (P * powers r k) x = ∑ i, P (lower x i k) := by
  rw [Virtual.powers_mono,mul_sum,Virtual.coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [mono_coeff]
  congr 1
  funext j
  by_cases h : j=i
  · subst j; simp [lower,basis]
  · have hn : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
    simp [lower,basis,h,hn]
end OPAC038.Fermion
