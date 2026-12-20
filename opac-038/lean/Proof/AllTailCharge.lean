import AllTailAtom

/-! Apply the improved moment bound without changing any failure event. -/
noncomputable section
open Finset Real
namespace OPAC038.Tilt.Tail
variable {N L : ℕ}


def powerCharge (L : ℕ) (a : Fin N → ℝ) (x : Box N) :=
  law L x * exp (9/8*(score L a x - variance a))

theorem power_nonneg (h : 0 < L) (a : Fin N → ℝ) (x : Box N) :
    0 ≤ powerCharge L a x := mul_nonneg (law_nonneg h _) (exp_pos _).le

theorem transform (h : 0 < L) (a : Fin N → ℝ) (ha : ∀ i, |a i| ≤ 1/2) :
    ∑ x : Box N, law L x * exp (9/8*score L a x) ≤ exp (9/8*variance a) := by
  have u (i : Fin N) : |9/8*a i| ≤ 9/16 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 9/8)]
    linarith only [ha i]
  simp only [law,score,variance,mul_sum,exp_sum,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin N => Fin (N+1))
        (fun i j => atom (freq L i) j * exp (9/8*(a i * fluct (freq L i) j)))]
  apply Finset.prod_le_prod
  · exact fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (atom_nonneg (freq_pos h i) _) (exp_pos _).le
  · intro i _
    simp_rw [← mul_assoc (9/8:ℝ) (a i),show (9/8:ℝ)*(2*(a i)^2) = 16/9*(9/8*a i)^2 by ring]
    exact mgf _ (freq_pos h i) (u i)

theorem power_total (h : 0 < L) (a : Fin N → ℝ) (ha : ∀ i, |a i| ≤ 1/2) :
    ∑ x, powerCharge L a x ≤ 1 := by
  simp only [powerCharge,mul_sub,exp_sub,← mul_div_assoc,← Finset.sum_div]
  exact (div_le_one (exp_pos _)).mpr (transform h a ha)

#print axioms transform
#print axioms power_total
end OPAC038.Tilt.Tail
