import CompactBox

/-!
A uniform estimate on the compact Gaussian reference law, after
conditioning on any measurable region containing the small box and
multiplication by a moderate positive weight.
-/
noncomputable section
open MeasureTheory Real
namespace OPAC038.Compact.Powers

variable {N d : ℕ} {R : ℝ}

def referenceLaw (N d : ℕ) (R : ℝ) := law (gaussian N (3*R)) (d+1)
def fluctuation (N d : ℕ) (R : ℝ) (x : Fin (d+1) → ℝ) :=
  (clipped (gaussian N (3*R)) (d+1) R x)^2/288

theorem reference_probability (big : 10^6 ≤ R) (dn : d+1 ≤ N) :
    IsProbabilityMeasure (referenceLaw N d R) :=
  law_probability (gaussian_ne_zero (by omega : 1 ≤ N) (by linarith : 1 ≤ 3*R))
    (by linarith) (gaussian_support _ _) d

theorem box_mass (big : 10^6 ≤ R) (dn : d+1 ≤ N) :
    1 - exp (-(N:ℝ)) ≤ (referenceLaw N d R).real (escaped (d+1) (R/64))ᶜ := by
  haveI := reference_probability big dn
  rw [measureReal_compl (escaped_measurable _ _),measureReal_univ_eq_one]
  exact sub_le_sub_left (escape_probability big dn) _

theorem local_moment (big : 10^6 ≤ R) (dn : d+1 ≤ N)
    {A : Set (Fin (d+1) → ℝ)} (contains : (escaped (d+1) (R/64))ᶜ ⊆ A)
    {H : (Fin (d+1) → ℝ) → ℝ} (hm : Measurable H)
    (small : ∀ᵐ x ∂(referenceLaw N d R).restrict A, |H x| ≤ fluctuation N d R x/2) :
    let μ := referenceLaw N d R
    let Y := fluctuation N d R
    IntegrableOn (fun x => exp (H x)) A μ ∧
      1/120 ≤ (∫ x in A, exp (H x) ∂μ) ∧
      IntegrableOn (fun x => exp (Y x/2)*exp (H x)) A μ ∧
      (∫ x in A, exp (Y x/2)*exp (H x) ∂μ) ≤ 3600 * (∫ x in A, exp (H x) ∂μ) := by
  intro μ Y
  haveI : IsProbabilityMeasure μ := reference_probability big dn
  have p : 1 ≤ N := by omega
  have a : (1:ℝ) ≤ N := by exact_mod_cast p
  have ex : exp (-(N:ℝ)) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [a,Real.add_one_le_exp (N:ℝ)])
  have mass : 1/2 ≤ ((μ.restrict A) Set.univ).toReal := by
    rw [Measure.restrict_apply_univ]
    apply le_trans _ (measureReal_mono (μ:=μ) contains)
    exact (by linarith only [ex] : 1/2 ≤ 1 - exp (-(N:ℝ))).trans (box_mass big dn)
  have pos : 0 < R := by linarith
  have nz := gaussian_ne_zero p (by linarith : 1 ≤ 3*R)
  have my : Measurable Y := ((clipped_measurable _ _ pos).pow_const 2).div_const _
  have y0 : ∀ x, 0 ≤ Y x := by intro x; unfold Y fluctuation;positivity
  have t := clipped_moment nz pos (gaussian_support _ _) d
  have yi : Integrable (fun x => exp (Y x)) μ := t.1
  have cap : (∫ x in A, exp (Y x) ∂μ) ≤ 30 :=
    (setIntegral_le_integral yi (ae_of_all _ fun _ => (exp_pos _).le)).trans t.2
  exact conditioned mass hm my (ae_of_all _ y0) small yi.integrableOn cap

end OPAC038.Compact.Powers
