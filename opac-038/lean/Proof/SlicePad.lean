import SliceRank
import SliceRestore

/-!
Zero padding preserves the clipped power sums. The cost of restoring
the original rank in their centring constants is at most one per
deleted entry, summed over the entire series.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Compact.Powers
variable {p n d : ℕ} {D R : ℝ} {μ : Measure ℝ}
open Slice

def pad (m : ℕ) (x : Fin p → ℝ) : Fin (p+m) → ℝ :=
  Fin.append x (fun _ => (0:ℝ))

theorem pad_cont (p m : ℕ) : Continuous (pad (p:=p) m) := by
  apply continuous_pi
  intro i
  cases i using Fin.addCases with
  | left j => simp only [pad, Fin.append_left];exact continuous_apply j
  | right j => simp only [pad, Fin.append_right];exact continuous_const

theorem pad_stat (rp : 0 < R) (m j : ℕ) (x : Fin p → ℝ) :
    S (clippedPower R j) (pad m x) = S (clippedPower R j) x := by
  have e : clippedPower R j 0 = 0 := by
    simp [clippedPower,clip,min_eq_right rp.le,max_eq_right (neg_nonpos.mpr rp.le)]
  rw [S,Fin.sum_univ_add]
  simp only [pad,Fin.append_left,Fin.append_right,e,sum_const_zero,add_zero,S]

theorem pad_bound [IsFiniteMeasure μ] [NoAtoms μ]
    (nz : μ ≠ 0) (hd : 0 ≤ D) (hs : ∀ᵐ x ∂μ, |x| ≤ D)
    (rp : 0 < R) (m : ℕ) (x : Fin p → ℝ) :
    clipped μ (p+m) R (pad m x) ≤ clipped μ p R x + m := by
  have a := shift_summable μ rp (pad m x)
  have b := shift_summable μ rp x
  have h := b.hasSum.add (hasSum_geometric_two.mul_left ((m:ℝ)/2))
  apply le_trans _ (show _ ≤ clipped μ p R x + m by
    simpa only [clipped,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using h.tsum_eq.le)
  apply a.tsum_le_tsum _ h.summable
  intro j
  have t := clipped_rank nz hd hs (Nat.le_add_right p m) rp j
  rw [Nat.add_sub_cancel_left, abs_sub_comm] at t
  have v := abs_sub_le (S (clippedPower R j) x) (average μ p (clippedPower R j))
    (average μ (p+m) (clippedPower R j))
  rw [pad_stat rp]
  have k : ((m:ℝ)/2) * (1/2:ℝ)^j = (m:ℝ)*R^(j+1) / (2*R)^(j+1) := by
    rw [mul_pow,pow_succ (2:ℝ) j,div_pow,one_pow]
    field_simp
    ring
  rw [k,← add_div]
  exact div_le_div_of_nonneg_right (v.trans (add_le_add_left t _)) (by positivity)

end OPAC038.Compact.Powers
