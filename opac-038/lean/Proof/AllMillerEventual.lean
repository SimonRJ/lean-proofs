import AllFlexPayoff
import AllMillerBase

/-! A comparison at the limiting squared-rank scale 16/25 yields
simultaneous margins for both normalizations in every sufficiently large
degree. The same simple representation witnesses both comparisons. -/
noncomputable section
open Real Filter Topology Equiv
namespace OPAC038.Limit
open Singletons WindowLaw Reduction SignCharacter

theorem eventual_miller
    (H : ∃ e : ℕ → List ℕ, (∀ᶠ n in atTop, Valid n (e n) ∧ (e n).getLast? = some 1) ∧
      Tendsto (fun n => (rank (e n):ℝ)^2 / √(n:ℝ)) atTop (𝓝 (16/25:ℝ)) ∧
      UniformComparison e) :
    ∀ᶠ n : ℕ in atTop,
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
      (ρ : Representation ℂ (Perm (Fin n)) V),
    IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
    (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
    let N := Nat.card {C : ConjClasses (Perm (Fin n)) //
      (LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C)))).re < 0}
    let D := Nat.card {C : ConjClasses (Perm (Fin n)) //
      LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C))) ≠ 0}
    let S := Nat.card {C : ConjClasses (Perm (Fin n)) //
      (Perm.sign (Classical.choose (ConjClasses.mk_surjective C)) : ℤ) < 0}
    let P := Nat.card (ConjClasses (Perm (Fin n)))
    0 < D ∧ S < N ∧ (559 : ℝ)/1000 ≤ (N : ℝ)/P ∧ (559 : ℝ)/1000 ≤ (N : ℝ)/D ∧
      (S : ℝ)/P + 59/1000 < (N : ℝ)/P ∧ (S : ℝ)/P + 59/1000 < (N : ℝ)/D := by
  obtain ⟨e,hv,hr,hc⟩ := H
  have limit := (payoff (by norm_num : (0:ℝ) < 16/25) hv hr hc).2.1
  have b : (559:ℝ)/1000 < predicted (16/25) := by linarith only [six_decimal.1]
  filter_upwards [hv,limit.eventually (lt_mem_nhds b),eventually_ge_atTop (3:ℕ)] with n v a hn
  obtain ⟨V,add,mod,fd,ρ,ir,tr,cnt⟩ := trace_row n (by omega) (e n) v.1
  have raw : (559:ℝ)/1000 ≤ (Miller.neg ρ : ℝ) / Nat.card (Classes n) := by
    rw [Miller.neg,cnt,← negative_eq]
    exact a.le
  have small := Miller.sign_lt_half hn
  rw [Miller.sign_fraction] at small
  change (oddClasses n:ℝ) / Nat.card (Classes n) < 1/2 at small
  have win : (oddClasses n:ℝ) / Nat.card (Classes n) + 59/1000 <
      (Miller.neg ρ : ℝ) / Nat.card (Classes n) := by linarith only [small,raw]
  have strict : oddClasses n < Miller.neg ρ := by
    by_contra! fail
    have q : (Miller.neg ρ : ℝ) / Nat.card (Classes n) ≤
        (oddClasses n:ℝ) / Nat.card (Classes n) :=
      div_le_div_of_nonneg_right (by exact_mod_cast fail) (by positivity)
    linarith only [win,q]
  have cmp := Miller.raw_le_fraction ρ
  exact ⟨V,add,mod,fd,ρ,ir,fun g => by rw [tr,Complex.intCast_im],
    Miller.nonzero_pos ρ ((Nat.zero_le _).trans_lt strict),strict,raw,raw.trans cmp,
    win,win.trans_le cmp⟩

#check @eventual_miller
#print axioms eventual_miller
end OPAC038.Limit
