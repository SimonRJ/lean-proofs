import TailClosure

/-!
## Power sums with positive radial weights and phase shifts

The square identity holds for arbitrary real weights.  The reference
bounds and the relative estimate only need the reference sum to stay
large.  In particular the original sum is allowed to vanish.
-/
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace OPAC038.Shift
open Outlier
variable {N : ℕ}

def wave (X q a : Fin N → ℝ) (u : ℝ) :=
  ∑ i, (q i : ℂ) * Complex.exp (Complex.ofReal (u*X i+a i)*Complex.I)

def deficit (X q a : Fin N → ℝ) (u : ℝ) (i j : Fin N) :=
  q i*q j*loss (u*(X i-X j)+(a i-a j))

theorem deficit_symm (X q a : Fin N → ℝ) (u : ℝ) (i j : Fin N) :
    deficit X q a u i j = deficit X q a u j i := by
  unfold deficit loss
  rw [mul_comm (q i),← cos_neg,show -(u*(X i-X j)+(a i-a j)) = u*(X j-X i)+(a j-a i) by ring]

theorem wave_square (X q a : Fin N → ℝ) (u : ℝ) :
    ‖wave X q a u‖^2 = (∑ i, q i)^2 - ∑ i, ∑ j, deficit X q a u i j := by
  let z := fun i => (q i : ℂ) * Complex.exp (Complex.ofReal (u*X i+a i)*Complex.I)
  have e (i j) : q i*q j - deficit X q a u i j = (z i * conj (z j)).re := by
    let b := u*(X i-X j)+(a i-a j)
    have eq : z i * conj (z j) = ((q i*q j:ℝ):ℂ) * Complex.exp (Complex.ofReal b * Complex.I) := by
      unfold z b
      rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,mul_mul_mul_comm,← Complex.exp_add]
      simp only [map_mul,map_add,Complex.conj_ofReal,Complex.conj_I]
      push_cast
      congr 2
      ring
    rw [eq,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
    unfold b deficit loss
    ring
  rw [sq (∑ i, q i),Finset.sum_mul,← sum_sub_distrib]
  simp_rw [Finset.mul_sum,← sum_sub_distrib,e,← Complex.re_sum,← Finset.mul_sum,← map_sum,
    ← Finset.sum_mul,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rfl

variable {R u : ℝ} {X q a : Fin N → ℝ} {I : Finset (Fin N)}

theorem ref_square (h : Narrow R X I) (hu : 0 ≤ u) (v : u*R ≤ 1/100)
    (hq : ∀ i, |q i - 1| ≤ u*R/100000) (ha : ∀ i, |a i| ≤ u*R/1000000) :
    (N:ℝ)^2/2 ≤ ‖wave (Outlier.replace X I) q a u‖^2 ∧
    ‖wave (Outlier.replace X I) q a u‖^2 ≤ 6/5*(N:ℝ)^2 := by
  have qlo (i) : 99/100 ≤ q i := by linarith only [v,(abs_le.mp (hq i)).1]
  have qhi (i) : |q i| ≤ 101/100 := by
    exact abs_le.mpr ⟨by linarith only [qlo i],by linarith only [v,(abs_le.mp (hq i)).2]⟩
  have small (i) : |u*Outlier.replace X I i+a i| ≤ 1/50 := by
    have hr : |Outlier.replace X I i| ≤ R := by
      unfold Outlier.replace
      split
      · exact h.size i (by assumption)
      · rw [abs_zero];exact h.pos.le
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hu]
    linarith only [mul_le_mul_of_nonneg_left hr hu,ha i,v]
  have real_part (i) : 9/10 ≤ q i * cos (u*Outlier.replace X I i+a i) := by
    have c : 99/100 ≤ cos (u*Outlier.replace X I i+a i) := by
      have t := (taylor ((small i).trans (by norm_num))).2.1
      have s := pow_le_pow_left₀ (abs_nonneg _) (small i) 2
      rw [sq_abs] at s
      unfold loss at t
      linarith only [s,t]
    exact (by norm_num : (9:ℝ)/10 ≤ 99/100*(99/100)).trans
      (mul_le_mul (qlo i) c (by norm_num) (by linarith only [qlo i]))
  have lo : (N:ℝ)*(9/10) ≤ (wave (Outlier.replace X I) q a u).re := by
    rw [wave,Complex.re_sum]
    simp_rw [Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
    have s := sum_le_sum (s:=Finset.univ) (fun i _ => real_part i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
    exact s
  have hi : ‖wave (Outlier.replace X I) q a u‖ ≤ (N:ℝ)*(101/100) := by
    apply (norm_sum_le _ _).trans
    simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp_ofReal_mul_I,mul_one]
    have s := sum_le_sum (s:=Finset.univ) (fun i _ => qhi i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
    exact s
  have d := lo.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  constructor
  · linarith only [pow_le_pow_left₀ (by positivity) d 2,sq_nonneg (N:ℝ)]
  · linarith only [pow_le_pow_left₀ (norm_nonneg _) hi 2,sq_nonneg (N:ℝ)]

variable {A B : ℂ}

theorem relative (pn : 0 < N) (ref : (N:ℝ)^2/2 ≤ ‖B‖^2 ∧ ‖B‖^2 ≤ 6/5*(N:ℝ)^2)
    (gap : 13/10*(N:ℝ)*(∑ i ∈ Iᶜ, loss (u*X i)) - 3/50*(N:ℝ)*Iᶜ.card*(u*R)^2 ≤
      ‖B‖^2 - ‖A‖^2) :
    ‖A‖^2 ≤ (1+drift R X I u)*‖B‖^2 := by
  have pn' : 0 < (N:ℝ) := by exact_mod_cast pn
  have pa : 0 ≤ ∑ i ∈ Iᶜ, loss (u*X i) := sum_nonneg fun _ _ => Outlier.nonneg _
  have pp : 0 ≤ (Iᶜ.card:ℝ)*(u*R)^2 := by positivity
  rw [add_mul,one_mul,← sub_le_iff_le_add',drift,div_mul_eq_mul_div,le_div_iff₀ pn']
  linarith only [mul_le_mul_of_nonneg_right gap pn'.le,
    mul_le_mul_of_nonneg_left ref.1 pp,mul_le_mul_of_nonneg_left ref.2 pa,
    mul_nonneg (sq_nonneg (N:ℝ)) pp,mul_nonneg (sq_nonneg (N:ℝ)) pa]

theorem relative_exp (pn : 0 < N) (ref : (N:ℝ)^2/2 ≤ ‖B‖^2 ∧ ‖B‖^2 ≤ 6/5*(N:ℝ)^2)
    (gap : 13/10*(N:ℝ)*(∑ i ∈ Iᶜ, loss (u*X i)) - 3/50*(N:ℝ)*Iᶜ.card*(u*R)^2 ≤
      ‖B‖^2 - ‖A‖^2) :
    ‖A‖ ≤ exp (drift R X I u / 2)*‖B‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(drift R X I u/2) = drift R X I u by push_cast;ring]
  apply (relative pn ref gap).trans
  rw [add_comm]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg _)

end OPAC038.Shift
