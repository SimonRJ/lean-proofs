import AllProfilePair

/-! Splitting the reciprocal-band excess off the logarithmic floor.
The prefix A and the target scale s enter through the actual slack
s−A². No lower bound on its ratio to s is imposed. -/
noncomputable section
open Real Finset
namespace OPAC038.Gap
open Tilt Tilt.ExactDegree Chord Arc Comparison Sweep
variable {ε s A X : ℝ}

theorem ratio_reserve {Y : ℝ} (he : 0 < ε) (hs : ε ≤ 1/100)
    (ps : 0 < s) (ha : A^2 ≤ s) (lo : (1-10*ε)*s ≤ X) (hi : X ≤ 2*s)
    (hy : 0 ≤ Y) (glob : Y ≤ X) (band : Y ≤ ((1+ε)*A)^2) :
    (s-A^2)/(16*s) * X ≤ X-(1-ε)*Y := by
  have diff : s-A^2 ≤ 13*ε*s + (X-Y) := by
    have r : (1+ε)^2 ≤ 1+3*ε := by nlinarith only [he,hs]
    linarith only [lo,band,mul_le_mul_of_nonneg_right r (sq_nonneg A),
      mul_le_mul_of_nonneg_left ha he.le]
  have xp : 0 ≤ X := le_trans (mul_nonneg (by linarith) ps.le) lo
  have extra : ε*X ≤ X-(1-ε)*Y := by
    linarith only [mul_le_mul_of_nonneg_left glob (by linarith : 0 ≤ 1-ε)]
  have debit : X-Y ≤ X-(1-ε)*Y := by
    linarith only [mul_nonneg he.le hy]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right diff xp,
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr glob),
    mul_le_mul_of_nonneg_left extra ps.le,mul_le_mul_of_nonneg_left debit ps.le,
    mul_nonneg (mul_nonneg he.le xp) ps.le]

variable {K : ℕ} {S : ℕ → ℂ} {f : ℕ → ℕ} {q d : ℝ}

/-- On the band, the global logarithmic payment leaves a fraction of
each term. Off the band only nonnegativity of the difference is used. -/
theorem split_reserve (z : Arc.C) (hq : 0 ≤ q)
    (he : 0 < ε) (hs : ε ≤ 1/100) (ps : 0 < s) (ha : A^2 ≤ s)
    (lo : (1-10*ε)*s ≤ X) (hi : X ≤ 2*s)
    (glob : ∀ k : ℕ, 1 ≤ k → k ≤ K → 0 < ‖S k‖ ∧ ‖S k‖^2 ≤ X)
    (band : ∀ k : ℕ, 1 ≤ k → k ≤ K → 1/d ≤ (k:ℝ) → (k:ℝ) ≤ 2/d →
      ‖S k‖ ≤ (1+ε)*A) :
    (s-A^2)/(16*s) * (∑ k ∈ (Icc 1 K).filter (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d),
      term z q f S k) ≤
    Sweep.deficit z q f S K - (1-ε)*(chargeSum z q f K/(2*X)) := by
  have xp : 0 < X := lt_of_lt_of_le (mul_pos (by linarith) ps) lo
  let L := fun k : ℕ => term z q f S k - (1-ε)*((Sweep.cycles f k:ℝ)*q^k*Kernel.dist2 z k/(2*X))
  have eq : (∑ k ∈ Icc 1 K, L k) ≤
      Sweep.deficit z q f S K - (1-ε)*(chargeSum z q f K/(2*X)) := by
    rw [show Icc 1 K = Ico 1 (K+1) by ext k;rw [mem_Ico,mem_Icc];omega,
      sum_Ico_eq_sum_range,Nat.add_sub_cancel,Sweep.deficit,chargeSum,Finset.sum_div,mul_sum,
      ← sum_sub_distrib]
    simp only [L,add_comm 1]
    apply sum_le_sum
    intro k _
    refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (by linarith : 0 ≤ 1-ε)) _
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (Kernel.nonneg _ _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show removed f (k+1) ≤ Sweep.cycles f (k+1) by
      unfold removed Sweep.cycles;split <;> simp)
  have localEq (k : ℕ) (hk : k ∈ Icc 1 K) :
      L k * X = term z q f S k * (X-(1-ε)*‖S k‖^2) := by
    have h := (glob k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).1
    unfold L term
    field_simp
    ring
  apply le_trans _ eq
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d) (Icc 1 K)) ?_)
  · refine sum_le_sum fun k hk => ?_
    obtain ⟨mem,kl,ku⟩ := mem_filter.mp hk
    obtain ⟨a,b⟩ := mem_Icc.mp mem
    have r := ratio_reserve he hs ps ha lo hi (sq_nonneg _) (glob k a b).2
      (pow_le_pow_left₀ (norm_nonneg _) (band k a b kl ku) 2)
    apply le_of_mul_le_mul_right _ xp
    rw [localEq k mem,mul_comm _ (term z q f S k),mul_assoc]
    exact mul_le_mul_of_nonneg_left r (term_nonneg z hq _)
  · intro k hk _
    apply nonneg_of_mul_nonneg_left _ xp
    rw [localEq k hk]
    refine mul_nonneg (term_nonneg z hq _) (sub_nonneg.mpr ?_)
    exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith : 1-ε ≤ 1)).trans
      (glob k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).2

#print axioms ratio_reserve
#print axioms split_reserve
end OPAC038.Gap
