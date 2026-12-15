import AllComparison
import Mathlib.Data.Nat.Prime.Basic

/-! Both possible choices in the description of a Section 2 row
are forced. The stopping test determines the full tail and the odd
first increment makes the correction unique modulo N. -/
noncomputable section
open Filter Topology
namespace OPAC038.AllScale
variable {n R : ℕ} {γ : ℝ} {t t' : List ℕ}

theorem Chain.unique (a : Chain γ n R t) (b : Chain γ n R t') : t = t' := by
  induction a generalizing t' with
  | stop p e =>
    cases b with
    | stop => rfl
    | more _ _ h _ => exact ((not_lt.mpr e) h).elim
  | more p l e g ih =>
    cases b with
    | stop _ h => exact ((not_lt.mpr h) e).elim
    | more _ _ _ h => exact congrArg (List.cons _) (ih h)

private theorem correct_unique {x y x' y' N B H : ℕ}
    (cop : N.Coprime B) (hn : 0 < N)
    (l : H ≤ y) (h : y < H+N) (l' : H ≤ y') (h' : y' < H+N)
    (eq : N*x+B*y = N*x'+B*y') : x = x' ∧ y = y' := by
  have d : N ∣ B * (y'-y) := by
    refine ⟨x-x',?_⟩
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  have e : N ∣ B * (y-y') := by
    refine ⟨x'-x,?_⟩
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  have u : y'-y = 0 := Nat.eq_zero_of_dvd_of_lt (cop.dvd_of_dvd_mul_left d) (by omega)
  have v : y-y' = 0 := Nat.eq_zero_of_dvd_of_lt (cop.dvd_of_dvd_mul_left e) (by omega)
  have hy : y = y' := by omega
  subst y'
  exact ⟨Nat.eq_of_mul_eq_mul_left hn (Nat.add_right_cancel eq),rfl⟩

theorem Constructed.unique {row row' : List ℕ} (h : Ready γ n)
    (a : Constructed γ n row) (b : Constructed γ n row') : row = row' := by
  obtain ⟨_,t,g,x,y,l,j,rfl,s⟩ := a
  obtain ⟨_,u,k,x',y',l',j',rfl,s'⟩ := b
  have ht := g.unique k
  subst u
  have cop : (N n).Coprime (B n) := by
    have q : Nat.Coprime 2 (B n) :=
      Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (B_bounds h).1)
    exact q.pow_left (exponent n)
  rw [Fit.shape,List.sum_append,Fit.join,Fit.join] at s s'
  have eq : N n*x+B n*y = N n*x'+B n*y' := by omega
  obtain ⟨rfl,rfl⟩ := correct_unique cop (by unfold N; positivity) l j l' j' eq
  rfl
end OPAC038.AllScale

namespace OPAC038.Limit
theorem section_unique {γ : ℝ} {e e' : ℕ → List ℕ} (hg : 0 < γ) (hu : γ < 1)
    (a : SectionTwo γ e) (b : SectionTwo γ e') : e =ᶠ[atTop] e' := by
  filter_upwards [AllScale.ready hg hu,a,b] with n h f g
  exact AllScale.Constructed.unique h f.1 g.1

#print axioms section_unique
end OPAC038.Limit
