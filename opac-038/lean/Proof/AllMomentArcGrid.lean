import AllMomentArcBase

/-! Uniform mesh comparison at a vanishing relative cost. -/
noncomputable section
open Finset Real MeasureTheory
namespace OPAC038.Tilt.AllMoment
open Arc Chord Comparison
variable {m L N H K j : ℕ} {R q : ℝ} {f : ℕ → ℕ}

theorem close (z w : C) (hm : 0 < m) (hN : m ≤ N)
    (e : code (mesh (N^2)) z = code (mesh (N^2)) w) {k : ℕ} (hk : k ≤ N) :
    |energy z k - energy w k| ≤ 1/(m:ℝ) := by
  have a := cell_close (Prod.mk.inj e).1
  have b := cell_close (Prod.mk.inj e).2
  have p := Complex.norm_le_abs_re_add_abs_im (z.val-w.val)
  rw [Complex.sub_re,Complex.sub_im] at p
  have h := mul_le_mul_of_nonneg_right p (by positivity : (0:ℝ) ≤ 1024*mesh (N^2))
  have v : ‖z.val-w.val‖*(1024*mesh (N^2)) ≤ 2 := by linarith only [a,b,h]
  unfold mesh at v
  push_cast at v
  have big : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have t : (k:ℝ)^3*m ≤ ((N:ℝ)^2)^3 := by
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) 3)
      (Nat.cast_le.mpr hN) (by positivity) (by positivity)).trans ?_
    rw [← pow_succ,← pow_mul]
    exact pow_le_pow_right₀ big (by norm_num)
  refine (energy_move z w k).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [v,mul_le_mul_of_nonneg_right t (norm_nonneg (z.val-w.val)),
    mul_nonneg (norm_nonneg (z.val-w.val)) (show 0 ≤ ((N:ℝ)^2)^3 by positivity)]

theorem clip_near (z w : C) (hm : 0 < m) (hN : m ≤ N)
    (e : code (mesh (N^2)) z = code (mesh (N^2)) w) {i : ℕ} (hi : i < N) :
    clipped m w i ≤ energy z (i+1) := by
  have a := close z w hm hN e (show i+1 ≤ N from hi)
  unfold clipped
  split
  · exact nn _ _
  · exact max_le (nn _ _) (by linarith only [(abs_le.mp a).1])

theorem clip_total (z : C) (hm : 0 < m) (hj : m ≤ j) :
    (1-16/(m:ℝ))*Arc.total z j ≤ ∑ i ∈ range j, clipped m z i := by
  have a : ∀ i, energy z (i+1) ≤ clipped m z i + (1/m + if i=0 then 1 else 0) := by
    intro i
    by_cases h : i=0
    · subst i
      rw [Nat.zero_add,energy_one]
      simp [clipped]
    · simp only [clipped, if_neg h]
      linarith only [le_max_right 0 (energy z (i+1)-1/m)]
  have b := sum_le_sum (s := range j) (fun i _ => a i)
  rw [sum_add_distrib, sum_add_distrib, sum_const,card_range,nsmul_eq_mul,
    sum_ite_eq' _ 0 (fun _ => (1:ℝ)),if_pos (by simp;omega)] at b
  change Arc.total z j ≤ _ at b
  have v : (m:ℝ) ≤ j := by exact_mod_cast hj
  have l : (j:ℝ)*(1/m)+1 ≤ 16/m*Arc.total z j := by
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    field_simp
    rw [div_le_div_iff_of_pos_right (by positivity)]
    linarith only [base z j (by omega),v]
  linarith only [b,l]

theorem total_move (z w : C) (hm : 0 < m) (hj : m ≤ j) (hjN : j ≤ N)
    (e : code (mesh (N^2)) z = code (mesh (N^2)) w) :
    Arc.total z j ≤ (1+8/(m:ℝ))*Arc.total w j := by
  have b : Arc.total z j ≤ ∑ i ∈ range j, (energy w (i+1)+1/m) := by
    apply sum_le_sum
    intro i hi
    have t := close z w hm (hj.trans hjN) e (le_trans (mem_range.mp hi : i+1 ≤ j) hjN)
    linarith only [(abs_le.mp t).2]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at b
  change Arc.total z j ≤ Arc.total w j + _ at b
  have l : (j:ℝ)*(1/m) ≤ 8/m*Arc.total w j := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,mul_one]
    exact div_le_div_of_nonneg_right (base w j (by omega)) (by positivity)
  linarith only [b,l]

#print axioms clip_near
#print axioms clip_total
#print axioms total_move
end OPAC038.Tilt.AllMoment
