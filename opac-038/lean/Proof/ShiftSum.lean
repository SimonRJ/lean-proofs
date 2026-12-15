import TailClosure

/-!
Ordered-pair accounting for two lists with inlier and outlier labels.
Keeping the factor counting the changes is essential when only one
label is replaced.
-/
noncomputable section
open Real Finset
namespace OPAC038.Shift
open Outlier

variable {N : ℕ} {R u y : ℝ} {I : Finset (Fin N)} {X : Fin N → ℝ}

theorem card_real (I : Finset (Fin N)) : (I.card:ℝ) ≤ N := by
  exact_mod_cast (show I.card ≤ N by simpa using card_le_univ I)

theorem near_charge (pn : 0 < N) (I : Finset (Fin N)) (y : ℝ)
    (G : Fin N → Fin N → ℝ)
    (keep : ∀ i ∈ I, ∀ j ∈ I, -((Iᶜ.card:ℝ)*y^2/10000) ≤ (N:ℝ)*G i j) :
    -((N:ℝ)*Iᶜ.card*y^2/10000) ≤ ∑ i ∈ I, ∑ j ∈ I, G i j := by
  have b := sum_le_sum (s:=I) fun i hi => sum_le_sum (s:=I) (keep i hi)
  simp only [sum_const,nsmul_eq_mul,← Finset.mul_sum] at b
  have q : 0 < (N:ℝ) := by exact_mod_cast pn
  apply le_of_mul_le_mul_left _ q
  have c := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) I.card) (card_real I) 2
  linarith only [b,mul_le_mul_of_nonneg_right c
    (show 0 ≤ (Iᶜ.card:ℝ)*y^2 by positivity)]

theorem cross_charge (h : Narrow R X I) (hu : 0 ≤ u) (v : u*R ≤ 1/100)
    (G : Fin N → Fin N → ℝ)
    (cross : ∀ i ∈ Iᶜ, ∀ j ∈ I, loss (u*X i-u*X j)-loss (u*X j) -
      (loss (u*X i)/1000 + (u*R)^2/1000) ≤ G i j) :
    (N:ℝ) * (669/1000 * (∑ i ∈ Iᶜ, loss (u*X i)) -
      57/2000 * Iᶜ.card * (u*R)^2) ≤ ∑ i ∈ Iᶜ, ∑ j ∈ I, G i j := by
  have per (i) (hi : i ∈ Iᶜ) : (N:ℝ) * (669/1000 * loss (u*X i) -
      57/2000 * (u*R)^2) ≤ ∑ j ∈ I, G i j := by
    have d := sum_le_sum (s:=I) (cross i hi)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at d
    have r := h.one hu v (X i)
    simp only [gain,mul_sub] at r
    have cost : 0 ≤ loss (u*X i)/1000 + (u*R)^2/1000 :=
      add_nonneg (div_nonneg (nonneg _) (by norm_num)) (by positivity)
    linarith only [r,d,mul_le_mul_of_nonneg_right (card_real I) cost]
  have s := sum_le_sum per
  simp only [← Finset.mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at s
  linarith only [s]

theorem pair_charge (pn : 0 < N) (h : Narrow R X I) (hu : 0 ≤ u) (v : u*R ≤ 1/100)
    (G : Fin N → Fin N → ℝ) (sym : ∀ i j, G i j = G j i)
    (keep : ∀ i ∈ I, ∀ j ∈ I, -((Iᶜ.card:ℝ)*(u*R)^2/10000) ≤ (N:ℝ)*G i j)
    (cross : ∀ i ∈ Iᶜ, ∀ j ∈ I, loss (u*X i-u*X j)-loss (u*X j) -
      (loss (u*X i)/1000 + (u*R)^2/1000) ≤ G i j)
    (far : ∀ i ∈ Iᶜ, ∀ j ∈ Iᶜ, 0 ≤ G i j) :
    1338/1000*(N:ℝ)*(∑ i ∈ Iᶜ, loss (u*X i)) -
      571/10000*(N:ℝ)*Iᶜ.card*(u*R)^2 ≤ ∑ i, ∑ j, G i j := by
  have a := near_charge pn I _ G keep
  have b : ∑ i ∈ I, ∑ j ∈ Iᶜ, G i j = ∑ i ∈ Iᶜ, ∑ j ∈ I, G i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sym _ _
  have c := sum_nonneg (s:=Iᶜ) fun i hi => sum_nonneg (s:=Iᶜ) (far i hi)
  have d := cross_charge h hu v G cross
  have e (i) := sum_add_sum_compl I (G i)
  rw [← sum_add_sum_compl I (fun i => ∑ j, G i j)]
  simp_rw [← e,sum_add_distrib]
  linarith only [a,b,c,d]

end OPAC038.Shift
