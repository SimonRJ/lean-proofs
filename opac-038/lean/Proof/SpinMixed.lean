import SpinSlices

/-!
# Mixed logarithms of power sums

The interaction is bounded by off-diagonal products only. We use the
principal logarithm and verify the branch by bounding its imaginary
part before exponentiation. All pair sums below are ordered.
-/
noncomputable section
open Finset
namespace OPAC038.Torus.Iterated.Fitted.Spin

theorem log_pair_bound {s t : ℂ} (small : ‖s‖ + ‖t‖ ≤ 1/2) :
    ‖Complex.log (1 + (s + t)) - (Complex.log (1 + s) + Complex.log (1 + t))‖ ≤
      3 * ‖s‖ * ‖t‖ := by
  have hs : ‖s‖ ≤ 1/2 := by linarith only [small,norm_nonneg t]
  have ht : ‖t‖ ≤ 1/2 := by linarith only [small,norm_nonneg s]
  have hu := (norm_add_le s t).trans small
  have den (z : ℂ) (hz : ‖z‖ ≤ 1/2) : 1/2 ≤ ‖1+z‖ := by
    have e := norm_sub_le (1+z) z
    rw [add_sub_cancel_right,norm_one] at e
    linarith only [e,hz]
  have nz (z : ℂ) (hz : ‖z‖ ≤ 1/2) : 1+z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (den z hz))
  let w := Complex.log (1+s) + Complex.log (1+t) - Complex.log (1+(s+t))
  have wn : ‖w‖ ≤ 3/2 := by
    unfold w
    apply (norm_sub_le _ _).trans
    linarith only [norm_add_le (Complex.log (1+s)) (Complex.log (1+t)),
      Complex.norm_log_one_add_half_le_self hs, Complex.norm_log_one_add_half_le_self ht,
      Complex.norm_log_one_add_half_le_self hu, hu, small]
  have wi := abs_le.mp ((Complex.abs_im_le_norm w).trans wn)
  have ew : Complex.exp w = 1 + s*t/(1+(s+t)) := by
    unfold w
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log (nz s hs),
      Complex.exp_log (nz t ht), Complex.exp_log (nz (s+t) hu)]
    have h := nz (s+t) hu
    field_simp
    ring
  have lw : Complex.log (1 + s*t/(1+(s+t))) = w := by
    rw [← ew, Complex.log_exp (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])]
  have r : ‖s*t/(1+(s+t))‖ ≤ 2 * ‖s‖ * ‖t‖ := by
    rw [norm_div, norm_mul]
    calc
      _ ≤ ‖s‖ * ‖t‖ / (1/2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (den _ hu)
      _ = _ := by ring
  have q := r.trans (show 2 * ‖s‖ * ‖t‖ ≤ 1/2 by
    linarith only [mul_le_mul hs ht (norm_nonneg _) (by norm_num)])
  have b := Complex.norm_log_one_add_half_le_self q
  rw [lw] at b
  rw [norm_sub_rev]
  change ‖w‖ ≤ _
  linarith only [b,r]

variable {ι κ : Type} [DecidableEq ι]

def logMix (I : Finset ι) (z : ι → ℂ) :=
  Complex.log (1 + ∑ i ∈ I, z i) - ∑ i ∈ I, Complex.log (1 + z i)

def offMass (I : Finset ι) (z : ι → ℂ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, if i = j then 0 else ‖z i‖ * ‖z j‖

theorem offMass_insert {I : Finset ι} {i : ι} (hi : i ∉ I) (z : ι → ℂ) :
    offMass (insert i I) z = 2 * ‖z i‖ * (∑ j ∈ I, ‖z j‖) + offMass I z := by
  unfold offMass
  simp only [Finset.sum_insert hi, if_pos rfl, zero_add, Finset.sum_add_distrib]
  have hu : (∑ j ∈ I, if i = j then 0 else ‖z i‖ * ‖z j‖) =
      ‖z i‖ * ∑ j ∈ I, ‖z j‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => if_neg (ne_of_mem_of_not_mem hj hi).symm
  have hv : (∑ j ∈ I, if j = i then 0 else ‖z j‖ * ‖z i‖) =
      (∑ j ∈ I, ‖z j‖) * ‖z i‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => if_neg (ne_of_mem_of_not_mem hj hi)
  rw [hu,hv]
  simp only [ite_true, if_pos rfl, zero_add]
  ring

theorem logMix_bound (I : Finset ι) (z : ι → ℂ)
    (small : ∑ i ∈ I, ‖z i‖ ≤ 1/2) :
    ‖logMix I z‖ ≤ (3/2) * offMass I z := by
  induction I using Finset.induction_on with
  | empty => simp [logMix,offMass]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi] at small
    have sm := (le_add_of_nonneg_left (norm_nonneg (z i))).trans small
    have mass := norm_sum_le I z
    have h := log_pair_bound (s:=z i) (t:=∑ j ∈ I, z j)
      ((add_le_add le_rfl mass).trans small)
    have e : logMix (insert i I) z =
        (Complex.log (1 + (z i + ∑ j ∈ I, z j)) -
          (Complex.log (1 + z i) + Complex.log (1 + ∑ j ∈ I, z j))) + logMix I z := by
      simp only [logMix, Finset.sum_insert hi]
      ring
    rw [e, offMass_insert hi]
    apply (norm_add_le _ _).trans
    linarith only [h, ih sm, mul_le_mul_of_nonneg_left mass (norm_nonneg (z i))]

theorem logMix_weighted (I : Finset ι) (K : Finset κ) (z : κ → ι → ℂ)
    (b : κ → ℝ) (hb : ∀ k ∈ K, 0 ≤ b k)
    (small : ∀ k ∈ K, ∑ i ∈ I, ‖z k i‖ ≤ 1/2) :
    ‖∑ k ∈ K, (b k : ℂ) * logMix I (z k)‖ ≤
      (3/2) * ∑ k ∈ K, b k * offMass I (z k) := by
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb k hk),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (logMix_bound I _ (small k hk)) (hb k hk)

/-- A pairwise estimate at distinct blocks suffices. Y represents
    the squared fluctuation in each block. No diagonal hypothesis
    on the weighted products is needed. -/
theorem logMix_from_pairs (I : Finset ι) (K : Finset κ) (z : κ → ι → ℂ)
    (b : κ → ℝ) (hb : ∀ k ∈ K, 0 ≤ b k)
    (small : ∀ k ∈ K, ∑ i ∈ I, ‖z k i‖ ≤ 1/2)
    (Y : ι → ℝ) (hY : ∀ i ∈ I, 0 ≤ Y i) {δ : ℝ} (hδ : 0 ≤ δ)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∑ k ∈ K, b k * (‖z k i‖ * ‖z k j‖) ≤ δ/2 * (Y i + Y j)) :
    ‖∑ k ∈ K, (b k : ℂ) * logMix I (z k)‖ ≤
      (3/2) * (I.card * δ) * ∑ i ∈ I, Y i := by
  apply (logMix_weighted I K z b hb small).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ K, b k *
        (if i = j then 0 else ‖z k i‖ * ‖z k j‖) := by
      simp only [offMass,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, δ/2 * (Y i + Y j) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases e : i = j
      · simp only [if_pos e,mul_zero,Finset.sum_const_zero]
        exact mul_nonneg (by positivity) (add_nonneg (hY i hi) (hY j hj))
      · simp only [if_neg e]
        exact sep i hi j hj e
    _ = _ := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      ring

#print axioms logMix_from_pairs
#print axioms log_pair_bound
#print axioms offMass_insert
#print axioms logMix_bound
#print axioms logMix_weighted
end OPAC038.Torus.Iterated.Fitted.Spin
